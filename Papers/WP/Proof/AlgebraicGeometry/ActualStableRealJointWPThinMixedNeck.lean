import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedOrigin

/-! Read every short pair as a physical simple orbit in a mixed length slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups

namespace Mixed

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
variable {L : Fin (n + 1) → ℝ} (hLen : ∀ i, 0 ≤ L i)
    (ρ : BorderedWP.MarkedRepresentation
      (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) L)
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ L hLen
open Set Physical.Surgery


theorem actual_neck (t : Fin n) (a b : D₁)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    (hl : physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 (1 / 2)) :
    ∃ K : NeckCut (S₁) 1 (label a b), K.a = a ∧ K.b = b := by
  obtain ⟨hd,hp⟩ := origin_pair hr t a b ha hb
  have ht := axial ρ (b * a) hl.1
  obtain ⟨A,hA,hj⟩ := Mixed.short_simple ρ (b * a)
    (Trinion.Walk.native_axial (S := (S₁)) hd hp) hp ht hl.2
  refine ⟨⟨a,b,rfl,A,hA,fun j => ?_⟩,rfl,rfl⟩
  exact ⟨1,Or.inl (by simpa using hj j)⟩

variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) L hLen).Words}
    {t : Fin n}
local notation "X" => toMarkedClass ρ
local notation "r₀" z:max => Prod.snd (readWords (S := S₁) (X) z)

theorem reverse_length (a b : D₁) :
    physicalLength (ρ.val.hom (b⁻¹ * a⁻¹)) = physicalLength (ρ.val.hom (b * a)) := by
  have he : b⁻¹ * a⁻¹ = a * (b * a)⁻¹ * a⁻¹ := by group
  rw [he,map_mul,map_mul,map_inv,map_inv,CoreMarking.physicalLength_conjugate,length_inv]

theorem find_orbit (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hl : R ≤ 1 / 2)
    (a b : D₁) (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    (hL : physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 R) :
    ∃ v : MulAction.orbit (S₁).G w, r₀ v.val ∈ Ioo 0 R := by
  obtain ⟨K,hk,hk'⟩ := actual_neck hr hLen ρ t a b ha hb ⟨hL.1,hL.2.trans_le hl⟩
  obtain ⟨u,hu⟩ := h.either K (hk.symm ▸ ha) (hk'.symm ▸ hb)
  rw [hk,hk'] at hu
  rcases hu with he|he
  · exact ⟨⟨_,u,he⟩,hL⟩
  refine ⟨⟨_,u,he⟩,?_⟩
  change physicalLength (ρ.val.hom (b⁻¹ * a⁻¹)) ∈ Ioo 0 R
  rwa [reverse_length hr ρ]

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
