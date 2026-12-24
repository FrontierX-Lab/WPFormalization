import Papers.WP.Proof.Geometry.MarkedParabolicPants.RelativeMarkedTransportWeights
import Mathlib.Topology.Compactness.Compact

/-! Compact representatives and actual finite movers turn local
invertibility into injectivity on the whole original invariant domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter Function Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

variable {ρ : FreeGroup Bool →* SL(2,ℝ)} {I V : Set ℝ}
variable {U C : Set ℍ} {s₀ : ℝ}
variable {φ : ℝ → ℍ → ℍ}

private theorem compact_fixed_word_no_collision
    (hI : IsOpen I) (hI₀ : s₀ ∈ I) (hU : IsOpen U) (hCU : C ⊆ U)
    (hC : IsCompact C) (hInv : ∀ g : FreeGroup Bool, ∀ z ∈ U, ρ g • z ∈ U)
    (hContinuous : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (I ×ˢ U))
    (hBase : ∀ z ∈ U, φ s₀ z = z)
    (hLocal : ∀ z ∈ U, ∃ T : Set (ℝ × ℍ), IsOpen T ∧ (s₀,z) ∈ T ∧
      InjOn (fun p : ℝ × ℍ => (p.1,φ p.1 p.2)) T)
    (g : FreeGroup Bool) :
    ∃ J : Set ℝ, IsOpen J ∧ s₀ ∈ J ∧
      ∀ s ∈ J, ∀ x ∈ C, ∀ y ∈ C, φ s x = φ s (ρ g • y) → x = ρ g • y := by
  let E : Set (ℝ × (ℍ × ℍ)) := {p | φ p.1 p.2.1 = φ p.1 (ρ g • p.2.2) → p.2.1 = ρ g • p.2.2}
  let f : ℝ × (ℍ × ℍ) → ℝ × ℍ := fun p => (p.1,p.2.1)
  let q : ℝ × (ℍ × ℍ) → ℝ × ℍ := fun p => (p.1,ρ g • p.2.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hq : Continuous q := continuous_fst.prodMk
    ((continuous_const_smul _).comp (continuous_snd.comp continuous_snd))
  have hE : ({s₀} : Set ℝ) ×ˢ (C ×ˢ C) ⊆ interior E := by
    rintro ⟨s,⟨x,y⟩⟩ ⟨hs,hx,hy⟩
    change s = s₀ at hs
    subst s
    apply mem_interior_iff_mem_nhds.mpr
    by_cases hxy : x = ρ g • y
    · obtain ⟨T,hT,hTx,hInj⟩ := hLocal x (hCU hx)
      have hTf : f ⁻¹' T ∈ 𝓝 ((s₀,x,y) : ℝ × (ℍ × ℍ)) :=
        (hT.preimage hf).mem_nhds hTx
      have hTq : q ⁻¹' T ∈ 𝓝 ((s₀,x,y) : ℝ × (ℍ × ℍ)) := by
        apply (hT.preimage hq).mem_nhds
        change (s₀,ρ g • y) ∈ T
        rwa [← hxy]
      filter_upwards [hTf,hTq] with p hp hP
      intro he
      have hEq : f p = q p := hInj hp hP (Prod.ext rfl he)
      exact congrArg Prod.snd hEq
    · have hS₁ : (s₀,x) ∈ I ×ˢ U := ⟨hI₀,hCU hx⟩
      have hS₂ : (s₀,ρ g • y) ∈ I ×ˢ U := ⟨hI₀,hInv _ _ (hCU hy)⟩
      have hFa : ContinuousAt (fun p : ℝ × ℍ => φ p.1 p.2) (f (s₀,x,y)) :=
        hContinuous.continuousAt ((hI.prod hU).mem_nhds hS₁)
      have hFb : ContinuousAt (fun p : ℝ × ℍ => φ p.1 p.2) (q (s₀,x,y)) :=
        hContinuous.continuousAt ((hI.prod hU).mem_nhds hS₂)
      have hF := hFa.comp' hf.continuousAt
      have hQ := hFb.comp' hq.continuousAt
      have hNe : φ s₀ x ≠ φ s₀ (ρ g • y) := by
        rw [hBase x (hCU hx),hBase _ (hInv _ _ (hCU hy))]
        exact hxy
      have hN := (hF.ne_iff_eventually_ne hQ).mp hNe
      filter_upwards [hN] with p hp
      exact fun hEq => False.elim (hp hEq)
  obtain ⟨J,T,hJ,_,hJ₀,hCT,hJT⟩ :=
    generalized_tube_lemma isCompact_singleton (hC.prod hC) isOpen_interior hE
  refine ⟨J,hJ,hJ₀ (mem_singleton s₀),?_⟩
  intro s hs x hx y hy
  have hp : ((s,x,y) : ℝ × (ℍ × ℍ)) ∈ J ×ˢ T := ⟨hs,hCT ⟨hx,hy⟩⟩
  have he : ((s,x,y) : ℝ × (ℍ × ℍ)) ∈ E := interior_subset (hJT hp)
  exact he

/-- The precise actual compact mover set suffices to bound every possible
collision of the global equivariant family. -/
theorem orbit_saturation_injective_of_compact_local
    {moving : ℝ → FreeGroup Bool →* SL(2,ℝ)}
    (hI : IsOpen I) (hI₀ : s₀ ∈ I) (hU : IsOpen U) (hCU : C ⊆ U)
    (hC : IsCompact C) (hInv : ∀ g : FreeGroup Bool, ∀ z ∈ U, ρ g • z ∈ U)
    (hContinuous : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (I ×ˢ U))
    (hBase : ∀ z ∈ U, φ s₀ z = z)
    (hLocal : ∀ z ∈ U, ∃ T : Set (ℝ × ℍ), IsOpen T ∧ (s₀,z) ∈ T ∧
      InjOn (fun p : ℝ × ℍ => (p.1,φ p.1 p.2)) T)
    (hEquiv : ∀ s ∈ I, ∀ g : FreeGroup Bool, ∀ z ∈ U,
      φ s (ρ g • z) = moving s g • φ s z)
    (hV : IsCompact V) (hV₀ : s₀ ∈ interior V) (hVI : V ⊆ I)
    (hMover : ∀ L : Set ℍ, IsCompact L →
      ({g : FreeGroup Bool | ∃ s ∈ V, ∃ z ∈ L, moving s g • z ∈ L} : Set (FreeGroup Bool)).Finite) :
    ∃ J : Set ℝ, IsOpen J ∧ s₀ ∈ J ∧ J ⊆ I ∧
      ∀ s ∈ J, InjOn (φ s) (markedSaturation ρ C) := by
  let F : ℝ × ℍ → ℍ := fun p => φ p.1 p.2
  let L := F '' (V ×ˢ C)
  have hL : IsCompact L := (hV.prod hC).image_of_continuousOn
    (hContinuous.mono (prod_mono hVI hCU))
  let G : Set (FreeGroup Bool) := {g | ∃ s ∈ V, ∃ z ∈ L, moving s g • z ∈ L}
  have hG : G.Finite := hMover L hL
  choose! J' hJ' h₀ hProp using fun g : FreeGroup Bool =>
    compact_fixed_word_no_collision hI hI₀ hU hCU hC hInv hContinuous hBase hLocal g
  let J := interior V ∩ ⋂ g ∈ G, J' g
  have hJ : IsOpen J := isOpen_interior.inter (hG.isOpen_biInter fun g _ => hJ' g)
  have hJ₀ : s₀ ∈ J := ⟨hV₀,mem_iInter₂.mpr fun g _ => h₀ g⟩
  refine ⟨J,hJ,hJ₀,fun _ hs => hVI (interior_subset hs.1),?_⟩
  intro s hs x hx y hy hxy
  have hV' : s ∈ V := interior_subset hs.1
  have hI' : s ∈ I := hVI hV'
  obtain ⟨a,p,hp,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨b,q,hq,rfl⟩ := mem_iUnion.mp hy
  change φ s (ρ a • p) = φ s (ρ b • q) at hxy
  have he : φ s p = moving s (a⁻¹*b) • φ s q := by
    rw [hEquiv s hI' a p (hCU hp),hEquiv s hI' b q (hCU hq)] at hxy
    rw [map_mul,map_inv,mul_smul,← hxy,inv_smul_smul]
  have hg : a⁻¹*b ∈ G := by
    refine ⟨s,hV',φ s q,⟨(s,q),⟨hV',hq⟩,rfl⟩,?_⟩
    rw [←he]
    exact ⟨(s,p),⟨hV',hp⟩,rfl⟩
  have he' : φ s p = φ s (ρ (a⁻¹*b) • q) := by
    rw [hEquiv s hI' (a⁻¹*b) q (hCU hq)]
    exact he
  have hd := hProp (a⁻¹*b) s ((mem_iInter₂.mp hs.2) _ hg) p hp q hq he'
  change ρ a • p = ρ b • q
  rw [hd,map_mul,map_inv,mul_smul,smul_inv_smul]

#print axioms orbit_saturation_injective_of_compact_local

end WP.V5.Stage1.MarkedPantsFamilyProposal
