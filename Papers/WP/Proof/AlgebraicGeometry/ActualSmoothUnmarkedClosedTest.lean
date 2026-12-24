import Papers.WP.Proof.AlgebraicGeometry.ActualLocalBaseNodalSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationNodalCoverReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStableBranchedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothUnmarked

/-! The high-genus valuative criterion from the closed fibre of the finite branched cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents StableBranchCover

variable {K : Type} [Field K] {g : ℕ}
local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K

/-- Only the closed fibre of the finite cover must be tested. All branch values
are distinct on the stable target, whose relative charts are part of the input. -/
def ClosedTest (V : Type) [CommRing V] [IsLocalRing V] [Algebra ℂ V] [Algebra V K]
    (F : StableMarkedCurveFamily (pt K) g 0) : Prop :=
  ∀ (B : Boundary K) (T : StableMarkedCurveFamily (pt V) 0 B.size)
    (f : F.prestable.curve ⟶ L) (u : (L) ⟶ T.prestable.curve)
    (N : Scheme.{0}) (i : F.prestable.curve ⟶ N) (j : N ⟶ T.prestable.curve),
    IsFinite f → Flat f → Surjective f → Etale (f ∣_ B.complement) →
    f ≫ π = F.prestable.projection →
    IsPullback u (π) T.prestable.projection (Spec.algebraMap V K) →
    IsIntegral T.prestable.curve → SepTree.Charts T.prestable.projection →
    (∀ l, B.marks l ≫ u = Spec.algebraMap V K ≫ T.prestable.marks l) →
    i ≫ j = f ≫ u →
    IsPullback i F.prestable.projection (j ≫ T.prestable.projection) (Spec.algebraMap V K) →
    i.ker = ⊥ → IsReduced N → IsFinite j → Surjective j → GeneralizingMap j →
    Flat (j ≫ T.prestable.projection) → IsProper (j ≫ T.prestable.projection) →
    LocallyOfFinitePresentation (j ≫ T.prestable.projection) →
    GeometricallyReduced (j ≫ T.prestable.projection) →
    (∃ d : ℕ, ∀ (E : Type) [Field E] (w : pt E ⟶ T.prestable.curve),
      Finite ↥(pullback j w) ∧ Nat.card ↥(pullback j w) ≤ d) →
    AtWorstNodal (pullback.snd (j ≫ T.prestable.projection)
      (Spec.map (CommRingCat.ofHom (residue V))))

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
  [Algebra V K] [IsFractionRing V K] [IsAlgClosed K] [CharZero K]

theorem model_of_closed (hg : 2 ≤ g)
    (F : StableMarkedCurveFamily (pt K) g 0) (h : ClosedTest V F) :
    SepTree.Attach.ModelExists V F := by
  obtain ⟨B,T,f,u,N,i,j,_,_,hf,hfl,hs,het,_,_,hp,hu,hT,hc,hm,he,hi,hk,hr,hj,hj',hgen,
      hflat,hpr,hl,hgr,hd,_,_⟩ := finite_stable (R := V) F
  have hn := h B T f u N i j hf hfl hs het hp hu hT hc hm he hi hk hr hj hj' hgen
    hflat hpr hl hgr hd
  exact Clutch.NodalProjection.model (by omega) F T B.stable j i hi
    (all_nodal_of_closed _ hn)

theorem smooth_unmarked (hg : 2 ≤ g)
    (h : ∀ F : StableMarkedCurveFamily (pt K) g 0,
      Smooth F.prestable.projection → ClosedTest V F) : StableReal.SmoothUnmarked g V K :=
  fun F hs => model_of_closed hg F (h F hs)
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
