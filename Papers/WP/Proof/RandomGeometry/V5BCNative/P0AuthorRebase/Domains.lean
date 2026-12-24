import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.CellVolume
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.RawReindex
import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceTail.HeadDisintegration
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Canonical

/-! Exact splitting of ordinary and red angular domains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

abbrev Angle := ℝ × ℝ

def sector (θ b : ℝ) : Set Angle :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ θ < z.1 + z.2 ∧ z.1 + z.2 < b}

theorem sector_open (θ b : ℝ) : IsOpen (sector θ b) := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)))

def cap (red : Bool) : ℝ := if red then Real.pi / 2 else Real.pi

def domain (red : Bool) (θ : ℝ) (s : Shape) : Set (Coordinates s) :=
  if red then {x | StrictAdmissible (2 * θ) s (doubleCoordinates s x)}
  else {x | StrictAdmissible θ s x}

theorem measurable_domain (red : Bool) (θ : ℝ) (s : Shape) :
    MeasurableSet (domain red θ s) := by
  cases red
  · exact measurableSet_strictAdmissible s θ
  · exact measurable_doubleCoordinates s (measurableSet_strictAdmissible s (2 * θ))

def chamber (red : Bool) (θ : ℝ) (s : Shape) : Measure (Coordinates s) :=
  (angleVolume s).restrict (domain red θ s)

instance chamber_sigmaFinite (red : Bool) (θ : ℝ) (s : Shape) :
    SigmaFinite (chamber red θ s) := by
  unfold chamber angleVolume
  infer_instance

theorem chamber_actual (θ : ℝ) (s : Shape) : chamber false θ s = cellMeasure θ s :=
  (cellMeasure_eq_strict θ s).symm

theorem chamber_red (s : Shape) : chamber true 0 s = patchCellMeasure (redPatch s) := by
  have he : domain true 0 s = {x | BlobPatchCell (redPatch s) x} := by
    ext x
    simp only [domain, ↓reduceIte, mul_zero, mem_ofPred_eq]
    exact (redIncoming_blobCell_double_iff s x).symm
  rw [chamber, he]
  rfl

theorem branch_mem {red : Bool} {θ : ℝ} (hθ : θ ∈ Ico 0 (cap red))
    (l r : Shape) (x : Coordinates (.node () l r)) :
    x ∈ domain red θ (.node () l r) ↔
      firstAngles l r x ∈ sector θ (cap red) ∧
      leftCoordinates l r x ∈ domain red (firstAngles l r x).1 l ∧
      rightCoordinates l r x ∈ domain red (firstAngles l r x).2 r := by
  rcases hθ with ⟨h₁,h₂⟩
  cases red
  · simp only [cap, domain, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq,
      StrictAdmissible, sector] at *
    tauto
  · simp only [cap, domain, ↓reduceIte, mem_ofPred_eq, StrictAdmissible,
      double_first, double_left, double_right, sector] at *
    constructor
    · rintro ⟨_,_,ha,hb,ht,hp,hl,hr⟩
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,hl,hr⟩
    · rintro ⟨⟨ha,hb,ht,hp⟩,hl,hr⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        hl,hr⟩

theorem split_join (l r : Shape) (z : Angle) (x : Coordinates l) (y : Coordinates r) :
    let p := (WP.V5.BC.splitBranch l r).symm (z,x,y)
    (firstAngles l r p, leftCoordinates l r p, rightCoordinates l r p) = (z,x,y) := by
  intro p
  change (WP.V5.BC.firstAngles l r p, WP.V5.BC.leftCoordinates l r p,
    WP.V5.BC.rightCoordinates l r p) = _
  rw [← WP.V5.BC.splitBranch_apply]
  exact MeasurableEquiv.apply_symm_apply _ _

end WP.V5.Brownian.BC.P0AuthorRebase
