import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedPantsIteration
import Papers.WP.Proof.Geometry.ActualClosedSystole
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.NoCuspCompact
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicUncutIsometry

/-! The true bounded systole starts the full quantitative cut on the
original closed surface, using its genuine nonempty extension theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set WP.External.HyperbolicPacking
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType WP.Geometry.HyperbolicCusps
open WP.V5.Local.Statements WP.V5.Stage1.PrimitiveTransport

/-- With zero actual cusps, the original complete surface has a full
bounded simple geodesic cut of its original pants rank. -/
theorem exists_actual_original_closed_bounded_pants_cut
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (β : Fin 0 ≃ ParabolicCuspClass Γ) :
    let r := pantsDimension (completeBorderedGeometry Γ hf).genus 0
    let A := (OrbitSurface.area Γ univ).toReal
    ∃ F : Finset (Classes.Primitive Γ), F.card = r ∧
      (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c))) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
      ∀ c ∈ F, Classes.length Γ c ≤ (8 : ℝ)^r *
        (A + max 0 (2 * Real.arcosh (2 + A / (2 * Real.pi)))) := by
  intro r A
  apply exists_actual_original_bounded_pants_cut_of_seed Γ hf β
  intro _
  let z := UpperHalfPlane.I
  have hz : z ∈ cutOpen Γ ∅ := by simp [cutOpen,upstairsCut,cutTrace]
  have hs : ∀ c ∈ (∅ : Finset (Classes.Primitive Γ)),
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c)) := by simp
  have hd : ∀ c ∈ (∅ : Finset (Classes.Primitive Γ)), ∀ d ∈ (∅ : Finset (Classes.Primitive Γ)),
      c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d) := by simp
  have hCount : Nat.card (ParabolicCuspClass (pieceGroup Γ ∅ z)) = 0 :=
    (empty_cut_cusp_count Γ z).trans ((Nat.card_congr β).symm.trans (Nat.card_fin 0))
  have hc := WP.V5.Stage1.NativePantsEnds.finite_cut_whole_compact_of_no_cusps
    Γ ∅ z hz hf hs hd hCount
  let e := WP.Spectral.RelativeGeodesic.emptyCutIsometry Γ z
  have hFull : IsCompact (univ : Set (OrbitSurface Γ)) := by
    change IsCompact (univ : Set (ConvexDomain.Space (pieceGroup Γ ∅ z)
      (pieceDomain Γ ∅ z))) at hc
    simpa only [image_univ,e.surjective.range_eq] using hc.image e.continuous
  obtain ⟨u,hLen,_,hSimple⟩ := ActualSurface.exists_actual_closed_systole_of_finite_area Γ hf hFull
  let c := Classes.classOf Γ u
  have hRel : conjugateOrInverse u.deck (Classes.representative Γ c).deck :=
    (Classes.class_eq_iff Γ _ _).mp (Classes.class_representative Γ c).symm
  refine ⟨c,(Classes.length_classOf Γ u).trans_le hLen.le,?_⟩
  exact (rawAxis_injOn_iff_of_relation Γ u (Classes.representative Γ c) hRel).mp hSimple

end WP.Geometry.HyperbolicModel.FiniteCut
