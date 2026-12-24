import Papers.WP.Proof.Spectral.WeilPetersson.OrbitDescriptor
import Papers.WP.Proof.Spectral.WeilPetersson.OrbitBoundary

/-! Stability and Euler characteristic under contraction, including loops. -/

noncomputable section
set_option autoImplicit false
open Function Finset

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D : MulticurveCutData n r} {ι : Fin q ↪ Fin r}

namespace DeletedPartition

variable (p : DeletedPartition D ι)

theorem coarse_stable (hs : ∀ a, Stable (D.genus a) (D.boundaryCount a))
    (c : Fin p.size) : Stable (p.coarse.genus c) (p.coarse.boundaryCount c) := by
  have hb : (∑ a ∈ p.block c, D.boundaryCount a) =
      p.coarse.boundaryCount c + 2 * (p.removed c).card :=
    sum_boundaryCount_block (D := D) (E := p.coarse) ι p.parent (fun _ => false)
      p.gluing.cusp_eq p.gluing.edge_eq p.deleted_eq c
  have hs' : (∑ _a ∈ p.block c, 3) ≤
      ∑ a ∈ p.block c, (2 * D.genus a + D.boundaryCount a) :=
    sum_le_sum fun a _ => hs a
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum, hb] at hs'
  have hne := Finset.card_pos.mpr (p.block_nonempty c)
  have hg := p.coarse_genus c
  unfold Stable
  omega

theorem block_sum : (∑ c, (p.block c).card) = D.components := by
  have h := sum_card_fiberwise_eq_card_filter univ univ p.parent
  simpa only [block,mem_univ,filter_true,card_univ,Fintype.card_fin] using h

theorem removed_sum : (∑ c, (p.removed c).card) + q = r := by
  classical
  let kept := fun i : Fin r => i ∈ Set.range ι
  have h : univ.filter kept = univ.image ι := by ext; simp [kept]
  have hk : (univ.filter kept).card = q := by
    rw [h, card_image_of_injective _ ι.injective, card_univ, Fintype.card_fin]
  have hs := sum_card_fiberwise_eq_card_filter (univ.filter (fun i => ¬kept i))
    univ (fun i => p.parent (D.edgeVertex (i,0)))
  simp only [mem_univ, filter_filter, and_true] at hs
  have he : (∑ c, (p.removed c).card) = (univ.filter (fun i => ¬kept i)).card := hs
  have htotal := card_filter_add_card_filter_not (s := univ) kept
  rw [hk,card_univ,Fintype.card_fin] at htotal
  omega

theorem coarse_euler {g : ℕ}
    (he : (∑ a, D.genus a) + r + 1 = g + D.components) :
    (∑ c : Fin p.coarse.components, p.coarse.genus c) + q + 1 =
      g + p.coarse.components := by
  have hg := Finset.sum_congr (s₁ := univ) rfl (fun c _ => p.coarse_genus c)
  have hsum : (∑ c, ∑ a ∈ p.block c, D.genus a) = ∑ a, D.genus a :=
    sum_fiberwise univ p.parent D.genus
  have hg' := (Finset.sum_add_distrib (s := univ) (f := fun c : Fin p.size => p.coarse.genus c)
      (g := fun c => (p.block c).card)).symm.trans hg
  simp only [sum_add_distrib,p.block_sum,hsum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at hg'
  have hdel := p.removed_sum
  change (∑ c : Fin p.size, p.coarse.genus c) + q + 1 = g + p.size
  omega

end DeletedPartition

end WP.External.MulticurveCutData
