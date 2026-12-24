import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilCombination
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTwoFrameEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameRegularity

/-! The entire scheme-theoretic fibre of a flat pencil is cut out by
the moving section, including on frames which meet the pole divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

variable {e : ℕ} (s t : actualZariskiLinePowerSections O u e)
local notation "nv" => actualZariskiLinePowerSections_nonvanishing O u
local notation "ratio" => actualPositivePowerPencilCoordinate O u

variable (hu : ∀ i j, IsUnit (u i j)) (ha : ∀ i, IsAffineOpen (W O i))

private theorem disjoint_test {Y : Scheme.{0}} (f : Y ⟶ X) [IsClosedImmersion f] :
    (f.ker.support : Set X) = Set.range f := by
  rw [Scheme.Hom.support_ker, (IsClosedImmersion.isClosedEmbedding f).isClosed_range.closure_eq]

include hu ha in
theorem outside {Y : Scheme.{0}} (f : Y ⟶ X) [IsClosedImmersion f]
    (hO : iSup O = ⊤) (h : Equation O u f t) {x : X} (hx : x ∉ Set.range f) :
    x ∈ nv t := by
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup O from hO.symm ▸ Set.mem_univ _)
  have he : f.ker.ideal ⟨W O i, ha i⟩ = Ideal.span {t.val i} := by
    rw [Scheme.Hom.ker_apply]
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact h.kernel i z
  rw [← disjoint_test f] at hx
  have hm := (local_support f.ker (ha i) _ he (show x ∈ W O i from ⟨trivial,hi⟩)).not.mp hx
  rw [not_not, chart_eq O u t hu i] at hm
  exact hm.1

variable (hA : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s))
    (hc : actualZariskiLinePowerSections_nonvanishing O u s ⊔
      actualZariskiLinePowerSections_nonvanishing O u t = ⊤)
    (E : X ⟶ projectiveLine K) [Flat E] (a : K)

local notation "j" => linePolynomialChart K false
local notation "fstE" => pullback.fst E (affinePoint K a)

omit [Flat E] in
private theorem range_subset (he : E ⁻¹ᵁ (linePolynomialChart K false).opensRange = nv s) :
    Set.range fstE ⊆ (nv s : Set X) := by
  rintro _ ⟨z,rfl⟩
  rw [← he]
  change E (fstE z) ∈ Set.range j
  have hz : E (fstE z) = affinePoint K a (pullback.snd E (affinePoint K a) z) :=
    congrArg (fun m : (pullback E (affinePoint K a) : Scheme.{0}) ⟶ projectiveLine K => m z)
      (pullback.condition (f := E) (g := affinePoint K a))
  rw [hz]
  exact ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))
    (pullback.snd E (affinePoint K a) z), rfl⟩

include hu ha hA hc

set_option maxHeartbeats 1500000 in
-- Restrict the affine fibre equations, then descend across the original frame.
theorem pencil_equation
    (he : E ⁻¹ᵁ (linePolynomialChart K false).opensRange = nv s)
    (hp : (nv s).ι ≫ E = phi q (nv s) (ratio s t) ≫ linePolynomialChart K false) :
    Equation O u fstE (pencil q O u s t a) := by
  let : IsClosedImmersion (affinePoint K a) := point_closed a
  let w := ratio s t - scalar q (nv s) a
  have hi : (fstE).ker.ideal ⟨_, hA⟩ = Ideal.span {w} := chart_ideal q _ _ E a hA hp
  have hr : IsLeftRegular w := chart_regular q _ _ E a hA hp
  have l (i : ι) : X.basicOpen (s.val i) ≤ nv s :=
    le_iSup (actualZariskiLinePowerSections_chartOpen O u s) i
  have hb (i : ι) : IsUnit (openCoefficientRestriction (X.basicOpen_le (s.val i)) (s.val i)) :=
    X.toRingedSpace.isUnit_res_basicOpen (s.val i)
  constructor
  · intro i T hT
    apply extend_regular (ha i) (s.val i) _ (frame_cover q O u s t a hu hc i) _ hT
    rw [frame_read q O u s t a hu i (l i)]
    exact (hb i).isRegular.left.mul (regular_res hA ((ha i).basicOpen _) (l i) w hr)
  · intro i z
    have hk : (fstE).ker.ideal ⟨_, ha i⟩ = Ideal.span {(pencil q O u s t a).val i} := by
      apply extend_ideal (fstE).ker (ha i) (s.val i) _ (frame_cover q O u s t a hu hc i)
      · rw [disjoint_test, chart_eq O u s hu i]
        exact fun _ h => ⟨range_subset O u s E a he h.1,h.2.2⟩
      · rw [frame_read q O u s t a hu i (l i), Ideal.span_singleton_mul_left_unit (hb i)]
        rw [← (fstE).ker.map_ideal (U := ⟨_, (ha i).basicOpen _⟩) (V := ⟨_, hA⟩) (l i),
          hi, Ideal.map_span, Set.image_singleton]
        rfl
    rw [Scheme.Hom.ker_apply] at hk
    change z ∈ RingHom.ker ((fstE).app (W O i)).hom ↔ _
    rw [hk, Ideal.mem_span_singleton]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
