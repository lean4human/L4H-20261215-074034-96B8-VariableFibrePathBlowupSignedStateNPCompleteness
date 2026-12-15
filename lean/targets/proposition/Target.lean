import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Basic

abbrev PathBlowupSignedState.Word := List Bool

/-- Write each bit after a marker bit, and append a zero marker to the block. -/
def PathBlowupSignedState.bitBlock (bits : PathBlowupSignedState.Word) :
    PathBlowupSignedState.Word :=
  bits.flatMap (fun bit => [true, bit]) ++ [false]

def PathBlowupSignedState.natBlock (n : ℕ) : PathBlowupSignedState.Word :=
  PathBlowupSignedState.bitBlock (Computability.encodeNat n)

def PathBlowupSignedState.verifierInput
    (input : PathBlowupSignedState.Word × PathBlowupSignedState.Word) :
    PathBlowupSignedState.Word :=
  PathBlowupSignedState.bitBlock input.1 ++ input.2

structure PathBlowupSignedState.Instance where
  pathSize : ℕ
  fibreSize : ℕ
  edgeCodes : List ℕ
  involutions : List Bool

/-- The edge table lists every forward edge in fibre, tail, head order.
    An edge code is twice its zero-based class index plus its sign bit. -/
def PathBlowupSignedState.encode (inst : PathBlowupSignedState.Instance) :
    PathBlowupSignedState.Word :=
  PathBlowupSignedState.natBlock inst.pathSize ++ PathBlowupSignedState.natBlock inst.fibreSize ++
    PathBlowupSignedState.natBlock inst.edgeCodes.length ++
    inst.edgeCodes.flatMap PathBlowupSignedState.natBlock ++ inst.involutions

def PathBlowupSignedState.Valid (inst : PathBlowupSignedState.Instance) : Prop :=
  4 ≤ inst.pathSize ∧
  2 ≤ inst.fibreSize ∧
  inst.edgeCodes.length = (inst.pathSize - 1) * inst.fibreSize * inst.fibreSize ∧
  (∀ code ∈ inst.edgeCodes, code / 2 < inst.involutions.length) ∧
  (∀ j < inst.involutions.length, ∃ code ∈ inst.edgeCodes, code / 2 = j)

abbrev PathBlowupSignedState.Vertex (inst : PathBlowupSignedState.Instance) :=
  Fin inst.pathSize × Fin inst.fibreSize

def PathBlowupSignedState.Adjacent {inst : PathBlowupSignedState.Instance}
    (u v : PathBlowupSignedState.Vertex inst) : Prop :=
  u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val

def PathBlowupSignedState.Realizable (inst : PathBlowupSignedState.Instance) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (connection : Set A)
    (label : PathBlowupSignedState.Vertex inst → A) (gain : ℕ → A),
    Fintype.card A = (inst.pathSize + 1) * inst.fibreSize ∧
    0 ∉ connection ∧
    (∀ a ∈ connection, -a ∈ connection) ∧
    Function.Injective label ∧
    (∀ (u v : PathBlowupSignedState.Vertex inst), u ≠ v →
      (PathBlowupSignedState.Adjacent (inst := inst) u v ↔ label v - label u ∈ connection)) ∧
    (∀ (u v : PathBlowupSignedState.Vertex inst), u.1.val + 1 = v.1.val →
      let edgeIndex := (u.1.val * inst.fibreSize + u.2.val) * inst.fibreSize + v.2.val
      ∃ code : ℕ, inst.edgeCodes[edgeIndex]? = some code ∧
        label v - label u = (if code % 2 = 0 then gain (code / 2) else -gain (code / 2))) ∧
    (∀ j : ℕ, inst.involutions[j]? = some true → gain j + gain j = 0)

def PathBlowupSignedState.language (word : PathBlowupSignedState.Word) : Prop :=
  ∃ inst : PathBlowupSignedState.Instance,
    PathBlowupSignedState.encode inst = word ∧
    PathBlowupSignedState.Valid inst ∧ PathBlowupSignedState.Realizable inst

def PathBlowupSignedState.InNP (lang : PathBlowupSignedState.Word → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : PathBlowupSignedState.Word × PathBlowupSignedState.Word → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      PathBlowupSignedState.verifierInput (fun b : Bool => [b]) verify) ∧
    ∀ input, lang input ↔
      ∃ witness : PathBlowupSignedState.Word,
        witness.length ≤ bound.eval input.length ∧ verify (input, witness) = true

def PathBlowupSignedState.ReducesTo (source target : PathBlowupSignedState.Word → Prop) : Prop :=
  ∃ f : PathBlowupSignedState.Word → PathBlowupSignedState.Word,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun w : PathBlowupSignedState.Word => w) (fun w : PathBlowupSignedState.Word => w) f) ∧
    ∀ word, source word ↔ target (f word)

/-- Section 6, question 3, variable fibre size, with the explicit encoding of Section 4.3. -/
def wishpool_target_prop : Prop :=
  PathBlowupSignedState.InNP PathBlowupSignedState.language ∧
  ∀ source : PathBlowupSignedState.Word → Prop,
    PathBlowupSignedState.InNP source →
      PathBlowupSignedState.ReducesTo source PathBlowupSignedState.language
