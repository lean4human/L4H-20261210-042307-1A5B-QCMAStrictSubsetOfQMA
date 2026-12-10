import Mathlib

open scoped BigOperators

abbrev QCMASeparation.BitString := List Bool

/-- The disjoint yes- and no-sets specify the inputs covered by the promise. -/
structure QCMASeparation.PromiseProblem where
  yes : Set QCMASeparation.BitString
  no : Set QCMASeparation.BitString
  disjoint : Disjoint yes no

/-- Basis labels for a register of n qubits, indexed in wire order. -/
abbrev QCMASeparation.Basis (n : ℕ) := Fin n → Bool
abbrev QCMASeparation.Amplitudes (n : ℕ) := QCMASeparation.Basis n → ℂ

inductive QCMASeparation.Gate (n : ℕ)
  | hadamard (wire : Fin n)
  | phaseT (wire : Fin n)
  | notGate (wire : Fin n)
  | cnot (control target : Fin n) (distinct : control ≠ target)
  | toffoli (control₁ control₂ target : Fin n)
      (distinct : control₁ ≠ control₂ ∧ control₁ ≠ target ∧ control₂ ≠ target)

/-- The first m wires hold the witness. All later wires start in zero.
One extra zero wire ensures that there is an output wire even for m = 0. -/
structure QCMASeparation.Circuit (m : ℕ) where
  ancillaQubits : ℕ
  gates : List (QCMASeparation.Gate (m + ancillaQubits + 1))
  output : Fin (m + ancillaQubits + 1)

/-- Unary self-delimiting natural-number code with a false terminator. -/
def QCMASeparation.encodeNat (n : ℕ) : QCMASeparation.BitString :=
  List.replicate n true ++ [false]

/-- Each opcode fixes the number of wire indices that follow it. -/
def QCMASeparation.gateFields {n : ℕ} (gate : QCMASeparation.Gate n) : List ℕ :=
  match gate with
  | .hadamard wire => [0, wire.val]
  | .phaseT wire => [1, wire.val]
  | .notGate wire => [2, wire.val]
  | .cnot control target _ => [3, control.val, target.val]
  | .toffoli control₁ control₂ target _ => [4, control₁.val, control₂.val, target.val]

def QCMASeparation.encodeCircuit {m : ℕ} (c : QCMASeparation.Circuit m) : QCMASeparation.BitString :=
  ([m, c.ancillaQubits, c.output.val, c.gates.length] ++
    c.gates.flatMap QCMASeparation.gateFields).flatMap QCMASeparation.encodeNat

/-- A single finite-alphabet deterministic TM2 generates the circuits in polynomial time.
The unary header and the gate records make the width and gate count polynomially bounded. -/
def QCMASeparation.Uniform (m : ℕ → ℕ) (v : (x : QCMASeparation.BitString) → QCMASeparation.Circuit (m x.length)) : Prop :=
  ∃ generator : Turing.TM2ComputableInPolyTime
      (fun x : QCMASeparation.BitString => x) (fun code : QCMASeparation.BitString => code)
      (fun x : QCMASeparation.BitString => QCMASeparation.encodeCircuit (v x)),
    ∀ k : generator.tm.K, Finite (generator.tm.Γ k)

noncomputable def QCMASeparation.invSqrtTwo : ℂ :=
  ((Real.sqrt (2 : ℝ))⁻¹ : ℝ)

/-- For controlled classical reversible gates the input can be recovered by
applying the same basis permutation to the output label. -/
noncomputable def QCMASeparation.applyGate {n : ℕ} (gate : QCMASeparation.Gate n)
    (ψ : QCMASeparation.Amplitudes n) : QCMASeparation.Amplitudes n :=
  match gate with
  | .hadamard wire => fun b =>
      QCMASeparation.invSqrtTwo *
        (ψ (Function.update b wire false) +
          (if b wire = true then -(ψ (Function.update b wire true))
           else ψ (Function.update b wire true)))
  | .phaseT wire => fun b =>
      if b wire = true then ((1 + Complex.I) * QCMASeparation.invSqrtTwo) * ψ b
      else ψ b
  | .notGate wire => fun b =>
      ψ (Function.update b wire (Bool.not (b wire)))
  | .cnot control target _ => fun b =>
      if b control = true then ψ (Function.update b target (Bool.not (b target)))
      else ψ b
  | .toffoli control₁ control₂ target _ => fun b =>
      if b control₁ = true ∧ b control₂ = true then
        ψ (Function.update b target (Bool.not (b target)))
      else ψ b

/-- Tensor the witness with the zero state on the ancilla wires. -/
noncomputable def QCMASeparation.initialState {m : ℕ} (c : QCMASeparation.Circuit m)
    (ψ : QCMASeparation.Amplitudes m) : QCMASeparation.Amplitudes (m + c.ancillaQubits + 1) := by
  classical
  exact fun b =>
    if ∀ j : Fin (m + c.ancillaQubits + 1), m ≤ j.val → b j = false then
      ψ (fun i => b (Fin.castAdd (c.ancillaQubits + 1) i))
    else 0

/-- Born probability of measuring 1 on the designated output wire. -/
noncomputable def QCMASeparation.acceptance {m : ℕ} (c : QCMASeparation.Circuit m)
    (ψ : QCMASeparation.Amplitudes m) : ℝ :=
  let final := c.gates.foldl (fun state gate => QCMASeparation.applyGate gate state)
    (QCMASeparation.initialState c ψ)
  ∑ b : QCMASeparation.Basis (m + c.ancillaQubits + 1),
    if b c.output = true then Complex.normSq (final b) else 0

inductive QCMASeparation.WitnessKind
  | classicalString
  | quantumState

def QCMASeparation.LegalWitness {m : ℕ} (kind : QCMASeparation.WitnessKind) (ψ : QCMASeparation.Amplitudes m) : Prop :=
  match kind with
  | .classicalString =>
      ∃ w : QCMASeparation.Basis m, ψ w = 1 ∧
        ∀ b : QCMASeparation.Basis m, b ≠ w → ψ b = 0
  | .quantumState =>
      (∑ b : QCMASeparation.Basis m, Complex.normSq (ψ b)) = 1

/-- Generate the circuit on every binary string and test the thresholds on
the promised yes- and no-inputs. -/
def QCMASeparation.HasVerifier (kind : QCMASeparation.WitnessKind)
    (problem : QCMASeparation.PromiseProblem) : Prop :=
  ∃ (m : ℕ → ℕ) (v : (x : QCMASeparation.BitString) → QCMASeparation.Circuit (m x.length)),
    QCMASeparation.Uniform m v ∧
    (∀ x ∈ problem.yes, ∃ ψ : QCMASeparation.Amplitudes (m x.length),
      QCMASeparation.LegalWitness kind ψ ∧ (2 / 3 : ℝ) ≤ QCMASeparation.acceptance (v x) ψ) ∧
    (∀ x ∈ problem.no, ∀ ψ : QCMASeparation.Amplitudes (m x.length),
      QCMASeparation.LegalWitness kind ψ → QCMASeparation.acceptance (v x) ψ ≤ (1 / 3 : ℝ))

def QCMASeparation.QCMA : Set QCMASeparation.PromiseProblem :=
  { problem | QCMASeparation.HasVerifier .classicalString problem }

def QCMASeparation.QMA : Set QCMASeparation.PromiseProblem :=
  { problem | QCMASeparation.HasVerifier .quantumState problem }

/-- Strict containment for unrelativized binary promise problems. -/
def wishpool_target_prop : Prop :=
  QCMASeparation.QCMA ⊆ QCMASeparation.QMA ∧
    ∃ problem : QCMASeparation.PromiseProblem,
      problem ∈ QCMASeparation.QMA ∧ problem ∉ QCMASeparation.QCMA
