import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianLocal

/-! Straighten the actual framed waist while retaining translations at every finite marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

theorem correct_marks (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hc : IsCompact K)
    (hh : EqOn H id Kᶜ) {S : Set ℂ} (hs : S.Finite)
    {L : Set ℂ} (hl : IsClosed L) (ha : Disjoint S L) :
    ∃ (F : ℂ ≃ₜ ℂ) (B : Set ℂ), IsCompact B ∧ EqOn F id Bᶜ ∧ EqOn F H L ∧
      ∀ p ∈ S, ∀ᶠ z in 𝓝 p, F z = H p + (z-p) := by
  induction S, hs using Set.Finite.induction_on generalizing L with
  | empty => exact ⟨H,K,hc,hh,fun _ _ => rfl,by simp⟩
  | @insert p S hp hs ih =>
    have hpL : p ∉ L := fun h => disjoint_left.mp ha (mem_insert p S) h
    have hS : Disjoint S (insert p L) := by
      refine disjoint_left.mpr fun x hx he => ?_
      rcases he with rfl | he
      · exact hp hx
      · exact disjoint_left.mp ha (mem_insert_of_mem p hx) he
    obtain ⟨G,J,hJ,hG,hfix,hmarks⟩ := ih
      (show IsClosed (insert p L) by rw [←singleton_union]; exact isClosed_singleton.union hl) hS
    have hx : G p ∈ (G '' (S ∪ L))ᶜ := by
      rw [mem_compl_iff, G.injective.mem_set_image]
      exact fun he => he.elim hp hpL
    have ho := (G.isClosedMap _ (hs.isClosed.union hl)).isOpen_compl
    obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    obtain ⟨F,hF,hgf,hg⟩ := correct_one G hJ hG p hR
    have hd {x : ℂ} (hm : x ∈ S ∪ L) : G x ∉ closedBall (G p) R :=
      fun h => hr h (mem_image_of_mem _ hm)
    refine ⟨F,_,hJ.union (isCompact_closedBall (G p) R),hF,?_,?_⟩
    · exact fun x h => (hgf _ (hd (Or.inr h))).trans (hfix (mem_insert_of_mem p h))
    · intro x hm
      rcases hm with rfl | hm
      · rwa [hfix (mem_insert x L)] at hg
      · have he := (isClosed_closedBall.isOpen_compl.mem_nhds (hd (Or.inl hm)))
        filter_upwards [hmarks x hm, (G.continuous.continuousAt (x := x)).eventually he]
          with y hy hmem
        exact (hgf _ hmem).trans hy

open WP.Topology.PlanarMarkedJordanChange

theorem round_marks {ι : Type*} [Finite ι] (A : ℂ ≃ₜ ℂ) (p q : ι → ℂ)
    (hp : Injective p) (hq : Injective q)
    (hA : ∀ i, ‖A.symm (p i)‖ ≠ 1) (hB : ∀ i, ‖q i‖ ≠ 1)
    (hSide : ∀ i, ‖A.symm (p i)‖ < 1 ↔ ‖q i‖ < 1) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ EqOn H id Kᶜ ∧
      H '' (A '' sphere (0 : ℂ) 1) = sphere (0 : ℂ) 1 ∧
      ∀ i, ∀ᶠ z in 𝓝 (p i), H z = q i + (z-p i) := by
  obtain ⟨H,K,hK,hH,hpH,he⟩ := exists_compactly_supported_framed_cuff_change A
    (Homeomorph.refl ℂ) p q hp hq hA hB hSide
  have ha : Disjoint (range p) (A '' sphere (0:ℂ) 1) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨i,rfl⟩ ⟨z,hz,heq⟩
    apply hA i
    rw [← heq, A.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hz
  obtain ⟨F,B,hB',hF,hfix,hmarks⟩ :=
    correct_marks H hK hH (finite_range p) (A.isClosedMap _ isClosed_sphere) ha
  refine ⟨F,B,hB',hF,?_,fun i => ?_⟩
  · rw [hfix.image_eq,he]
    exact image_id _
  · rw [← hpH i]
    exact hmarks _ (mem_range_self _)

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
