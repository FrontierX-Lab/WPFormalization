import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopLift
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! Density and uniqueness for the normalization away from the two branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

theorem section_ext [IsSeparated q] (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (h : a o = b o) : a = b := by
  let _ := isClosedImmersion_of_comp_eq_id q a ha
  let _ := isClosedImmersion_of_comp_eq_id q b hb
  have hr : Set.range a ⊆ Set.range b := by
    rintro _ ⟨x,rfl⟩
    exact ⟨o,h.symm.trans (congrArg a (Subsingleton.elim o x))⟩
  obtain ⟨f,hf⟩ := reducedClosedImmersion_exists_lift_of_range_subset a b hr
  have hi : f = 𝟙 _ := by rw [← ha,← hf,Category.assoc,hb,Category.comp_id]
  rw [← hf,hi,Category.id_comp]

theorem fibre_smooth {x : X} (hx : P.m x = P.origin) : SmoothAt q x := by
  rcases (P.point_fibre _).mp hx with rfl | rfl
  · refine ⟨_,P.u,inferInstance,point P.f o,?_,?_⟩
    · exact congrArg (fun i : pt K ⟶ X => i o) P.a_eq
    rw [P.hq]
    exact P.sm
  refine ⟨_,P.u,inferInstance,point P.l o,?_,?_⟩
  · exact congrArg (fun i : pt K ⟶ X => i o) P.b_eq
  rw [P.hq]
  exact P.sm

private theorem closed_image [IsSeparated q] (ha : a ≫ q = 𝟙 _) :
    IsClosed ({a o} : Set X) := by
  let _ := isClosedImmersion_of_comp_eq_id q a ha
  have hr : Set.range a = {a o} := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact congrArg a (Subsingleton.elim u o)
    rintro rfl
    exact Set.mem_range_self _
  rw [← hr]
  exact a.isClosedEmbedding.isClosed_range

variable [IsAlgClosed K] [IsNoetherian X] [IsReduced X] [IsSeparated q]

theorem generic_off (h : AtWorstNodal q) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (y : genericPoints X) : P.m y.val ≠ P.origin := by
  rw [Ne,P.point_fibre,not_or]
  exact ⟨actualNodalGenericPoints_avoid_closed q h _ (closed_image ha) y,
    actualNodalGenericPoints_avoid_closed q h _ (closed_image hb) y⟩

theorem dominant (h : AtWorstNodal q) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _) :
    IsDominant P.V.ι := by
  constructor
  rw [DenseRange,Scheme.Opens.range_ι]
  refine Dense.mono ?_ (dense_iff_closure_eq.mpr genericPoints.closure)
  intro x hx
  rw [← P.local_preimage]
  exact (P.mem_off _).mpr (P.generic_off h ha hb ⟨x,hx⟩)

theorem lift_unique (h : AtWorstNodal q) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (u : X ⟶ X) (hu : u ≫ P.m = P.m) : u = 𝟙 _ := by
  let _ := P.finite
  let _ := P.dominant h ha hb
  apply ext_of_isDominant_of_isSeparated P.m (hu.trans (Category.id_comp _).symm) P.V.ι
  apply P.same_off
  · rw [Category.assoc,hu,Category.comp_id]
  intro x
  rw [Category.assoc,hu,P.unchanged]
  exact (P.mem_off _).mp (Set.mem_range_self x)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
