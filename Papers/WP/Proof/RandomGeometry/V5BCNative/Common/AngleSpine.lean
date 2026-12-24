import Papers.WP.Proof.RandomGeometry.V5BCFiniteDefinitions
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Literal BC angle trees and the one-ended leaf-rooted spine. The source
coordinate chart is recorded explicitly: stored coordinates are LEFT/RIGHT
child types, not the two corner angles used in BC (15). No surface decoder is
introduced here. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common
open MeasureTheory Set
open scoped ENNReal

/-- Internal corner cells are open. Incoming type zero is allowed, including
on the one-edge tree: this does not remove BC's root convention θ=0. -/
def StrictAdmissible (θ : ℝ) : (s : Shape) → Coordinates s → Prop
  | .nil, _ => 0 ≤ θ ∧ θ < Real.pi
  | .node () l r, x =>
      0 ≤ θ ∧ θ < Real.pi ∧
      0 < (firstAngles l r x).1 ∧ 0 < (firstAngles l r x).2 ∧
      θ < (firstAngles l r x).1 + (firstAngles l r x).2 ∧
      (firstAngles l r x).1 + (firstAngles l r x).2 < Real.pi ∧
      StrictAdmissible (firstAngles l r x).1 l (leftCoordinates l r x) ∧
      StrictAdmissible (firstAngles l r x).2 r (rightCoordinates l r x)

theorem strictAdmissible_admissible (s : Shape) :
    ∀ θ x, StrictAdmissible θ s x → Admissible θ s x := by
  induction s with
  | nil => intro θ x h; exact h
  | node v l r hl hr =>
    cases v
    intro θ x h
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      hl _ _ h.2.2.2.2.2.2.1, hr _ _ h.2.2.2.2.2.2.2⟩

abbrev StrictFiniteTree (θ : ℝ) := {t : FiniteTree // StrictAdmissible θ t.1 t.2}

def nonrootLeaves (t : FiniteTree) : ℕ := t.1.numLeaves
def totalLeaves (t : FiniteTree) : ℕ := nonrootLeaves t + 1
def surfaceCusps (t : FiniteTree) : ℕ := totalLeaves t + 1

theorem size_dictionary (t : FiniteTree) :
    totalLeaves t = nonrootLeaves t + 1 ∧
      surfaceCusps t = nonrootLeaves t + 2 := by
  constructor
  · rfl
  · simp [surfaceCusps, totalLeaves, Nat.add_assoc]

/-- BC's first/last/raw third corners for LEFT/RIGHT child types (a,b).
BC (22) calls its integration variables (α,β)=(b,a). -/
def rawCorners (a b : ℝ) : ℝ × ℝ × ℝ := (Real.pi - b, Real.pi - a, a + b)

theorem raw_corner_constraints (θ a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) :
    0 < (rawCorners a b).1 ∧ (rawCorners a b).1 < Real.pi ∧
    0 < (rawCorners a b).2.1 ∧ (rawCorners a b).2.1 < Real.pi ∧
    Real.pi < (rawCorners a b).1 + (rawCorners a b).2.1 ∧
    ((rawCorners a b).1 + (rawCorners a b).2.1 + θ < 2 * Real.pi ↔ θ < a + b) := by
  dsimp [rawCorners]
  constructor; linarith
  constructor; linarith
  constructor; linarith
  constructor; linarith
  constructor; linarith
  constructor <;> intro h <;> linarith

/-- Relative labels: root label zero fixes a global additive gauge. This is
not an assertion that physical Penner length and unit origin horocycle have
both been normalized independently. -/
def leftLabelIncrement (a b : ℝ) : ℝ :=
  2 * Real.log (Real.sin a / Real.sin (a + b))
def rightLabelIncrement (a b : ℝ) : ℝ :=
  2 * Real.log (Real.sin b / Real.sin (a + b))

/-- true means the infinite continuation is LEFT. The ordered angle pair is
always (finite-child type, infinite-child type), independently of orientation. -/
abbrev SpineStep := Bool × ((ℝ × ℝ) × FiniteTree)
def finiteType (s : SpineStep) : ℝ := s.2.1.1
def continuationType (s : SpineStep) : ℝ := s.2.1.2
def sideTree (s : SpineStep) : FiniteTree := s.2.2
def stepMass (s : SpineStep) : ℕ := nonrootLeaves (sideTree s)
def stepLabelIncrement (s : SpineStep) : ℝ :=
  2 * Real.log (Real.sin (continuationType s) /
    Real.sin (finiteType s + continuationType s))

def ValidStep (θ : ℝ) (s : SpineStep) : Prop :=
  0 < finiteType s ∧ 0 < continuationType s ∧
  θ < finiteType s + continuationType s ∧
  finiteType s + continuationType s < Real.pi ∧
  StrictAdmissible (finiteType s) (sideTree s).1 (sideTree s).2

/-- One ORIENTED split, including BC's exact F(a) H(b)/H(θ) factor. -/
def splitAngleMeasure (θ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun ab => ENNReal.ofReal (orientedSplitDensity θ ab.1 ab.2))

/-- Attach the ordinary critical finite tree, conditionally independently of
later continuation. Count on Bool supplies TWO orientations; no extra 1/2. -/
def spineStepMeasure (θ : ℝ) : Measure SpineStep :=
  (Measure.count : Measure Bool).prod
    ((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab, t))))

abbrev PrefixData (h : ℕ) := Fin h → SpineStep

def prefixMeasure : (h : ℕ) → ℝ → Measure (PrefixData h)
  | 0, _ => Measure.dirac (fun i => Fin.elim0 i)
  | h + 1, θ => (spineStepMeasure θ).bind (fun s =>
      (prefixMeasure h (continuationType s)).map (Fin.cons s))

abbrev Trajectory := ℕ → SpineStep

def incomingType (θ₀ : ℝ) (ω : Trajectory) : ℕ → ℝ
  | 0 => θ₀
  | n + 1 => continuationType (ω n)

def ValidTrajectory (θ₀ : ℝ) (ω : Trajectory) : Prop :=
  ∀ n, ValidStep (incomingType θ₀ ω n) (ω n)

abbrev Spine (θ₀ : ℝ) := {ω : Trajectory // ValidTrajectory θ₀ ω}

def takePrefix (h : ℕ) (ω : Trajectory) : PrefixData h := fun i => ω i.val

def prefixContext : (h : ℕ) → PrefixData h → PrefixContext
  | 0, _ => .hole
  | h + 1, p =>
    let s := p 0
    let rest := prefixContext h (fun i => p i.succ)
    let a := finiteType s
    let b := continuationType s
    let t := decode (sideTree s).1 (sideTree s).2
    if s.1 then .left (b, a) t rest else .right (a, b) t rest

theorem prefixContext_depth (h : ℕ) (p : PrefixData h) :
    prefixDepth (prefixContext h p) = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [prefixContext]
    split <;> simp [prefixDepth, ih]

/-- Raw edge labels are relative to the initial root edge, as in BC §4.1/7.1. -/
def trajectoryLabel (ω : Trajectory) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, stepLabelIncrement (ω i)

end WP.V5.Brownian.BC.Common
