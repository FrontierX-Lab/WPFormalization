import Papers.WP.Proof.Local.MarkedReference.ActualTargetOpenCore
import Papers.WP.Proof.Local.MarkedReference.ActualTargetEndLabels
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! Relate the two literal complete quotients through the exact same
finite-type model of the original geometric genus and actual ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Topology PrimitiveAxisBridge FiniteCut PhysicalCuspLabels
open WP.V5.Spectral.ActualCuspCountProof

private def orbitHomeomorph_of_eq {D G : Subgroup SL(2, ℝ)} (h : D = G) :
    OrbitSurface D ≃ₜ OrbitSurface G := by
  cases h
  exact Homeomorph.refl _

/-- The actual target full quotient has the standard model with the same
actual genus and exactly its prescribed cusp and physical boundary counts. -/
theorem actual_target_quotient_finite_type
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hD : pieceGroup Δ F z = l.group) (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
    {a k g : ℕ} (Q : PeripheralSystem Γ a) (B : BoundarySystem Γ k)
    (hg : OriginalBD.geometricGenus Δ F z hz hf hs hd = g) :
    Nonempty (OrbitSurface l.group ≃ₜ CompleteFiniteType.finiteTypeModel g (a + k)) := by
  let K := finiteCutCompactCore Δ F z hz
  let M := markedCoreBoundary Δ F hs hd z hz hf
  let b := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let E := actualTargetEndLabels Δ F z Γ l hD hC Q B
  obtain ⟨Bfree,m,V,hFree,_,hm,_⟩ := OriginalBD.borderedGeometry_genus_semantics Δ F z hz hf hs hd
  let := finite_cut_boundary_components Δ F hs hd z hz
  let := finite_finiteCutCuspClasses Δ F z hz hf
  have hI : Nat.card (markedIndex Δ F z) =
      Nat.card (ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) +
        Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) := Nat.card_sum
  have hM : m = a + k := hm.trans (hI.symm.trans ((Nat.card_congr E.symm).trans (Nat.card_fin _)))
  have hG : b.genus = g := hg
  have hUV : Nonempty (StandardOrientable.PairModel K M g (a + k)) := by
    have hV : Nonempty (StandardOrientable.PairModel K Bfree b.genus m) := ⟨V⟩
    simpa only [hFree,hM,hG] using hV
  obtain ⟨U⟩ := hUV
  obtain ⟨e⟩ := actual_target_quotient_openCore Δ F hs hd z hz hf
  exact ⟨(orbitHomeomorph_of_eq hD.symm).trans (e.trans
    (U.homeomorph.subtype (fun p => not_congr (U.mem_boundary_iff p))))⟩

/-- The two actual complete quotients with the prescribed original genus
and the same number of true ends are homeomorphic. -/
theorem actual_same_genus_quotients_homeomorph
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hD : pieceGroup Δ F z = l.group) (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
    {a k g : ℕ} (Q : PeripheralSystem Γ a) (B : BoundarySystem Γ k)
    (R : CofiniteSurfaceGroup) (r : SL2Lift (Deck R.val))
    [DiscreteTopology r.group] [IsCancelSMul r.group ℍ]
    (P : PeripheralSystem R.val (a + k)) (pants : ReferencePants R P g)
    (hg : OriginalBD.geometricGenus Δ F z hz hf hs hd = g) :
    Nonempty (OrbitSurface r.group ≃ₜ OrbitSurface l.group) := by
  let hR := actual_reference_native_finite_area R r
  have hGn := actual_reference_geometricGenus R r hR P pants
  have hCn : CompleteFiniteType.cuspNumber r.group = a+k := actual_cuspClass_card R.val r P
  have hRModel : Nonempty (OrbitSurface r.group ≃ₜ CompleteFiniteType.finiteTypeModel g (a + k)) := by
    rw [← hGn,← hCn]
    exact ⟨CompleteFiniteType.finiteTypeHomeomorph r.group hR⟩
  obtain ⟨eR⟩ := hRModel
  obtain ⟨eΓ⟩ := actual_target_quotient_finite_type Γ l Δ hf F hs hd z hz hD hC Q B hg
  exact ⟨eR.trans eΓ.symm⟩

end WP.V5.Local.MarkedReference
