import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationContradiction

/-! Primitive reduction for aligned sections with different marking sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g m)
    (G : StableMarkedCurveFamily (pt V) g n)

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2300000 in
-- Test on the generic point of a special component where the original coefficient is nonzero.
theorem reduction [IsAlgClosed K]
    (f : (W).prestable.curve ⟶ (U).prestable.curve) [IsIso f]
    (hf : f ≫ (U).prestable.projection = (W).prestable.projection)
    {d : ℕ} (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d)
    (y : ringOf G) (hy : y ∈ actualStablePowerPiece G d)
    (z : ringOf W) (r : V) (hr : r ∈ maximalIdeal V)
    (h : ∀ {L : Type} [Field L] (s : pt L ⟶ (W).prestable.curve) [Flat s],
      Aligned U W (s ≫ f) s (pull F t x) z)
    (he : pull G t y = algebraMap V K r • z) :
    pull G (Spec.algebraMap V (ResidueField V)) y = 0 := by
  by_contra hn
  obtain ⟨x,rfl⟩ := of_piece F hx
  obtain ⟨y,rfl,i,w,hw⟩ := exists_special G hy hn
  obtain ⟨C,hC,hv⟩ := actualStableGaussCentre_exists K G w (y.val i) hw
  let _ : IsProper p := F.prestable.proper
  obtain ⟨s,v,hs,hs',hu,hm⟩ := actualGenericMap_liftAtValuation q p K C.B C.L
    f hf C.b C.projection
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
    (show v (closedPoint C.B) ∈ ⨆ j, chart F j from (frames F).covers ▸ Opens.mem_top _)
  let _ : Flat (Spec.algebraMap C.B C.L ≫ v) :=
    actualGenericMap_flat q p f C.b s v hs hm
  let _ : SurjectiveOnStalks (Spec.algebraMap C.B C.L ≫ v) :=
    actualGenericMap_surjectiveOnStalks q p f C.b s v hs hm
  let _ : IsPreimmersion t := IsPreimmersion.of_isLocalization V⁰
  let _ : Flat (s ≫ f ≫ pullback.fst p t) := by rw [← hm]; infer_instance
  let _ : Flat s := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (g := f ≫ pullback.fst p t) (snd := s)
      (f := s ≫ f ≫ pullback.fst p t) ⟨Category.id_comp _⟩) inferInstance
  exact impossible F G C (s ≫ f) s v (hm.trans (Category.assoc _ _ _).symm) hs.symm hs' hu
    i j ((G.prestable.curve.basicOpen_le _ hw).2) hj x y z hC hv r hr (@h C.L _ s _) he
    (Iso.refl ((Scheme.Modules.pullback s).obj (line W)))

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
