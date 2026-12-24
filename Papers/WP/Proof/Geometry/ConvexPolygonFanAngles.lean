import Papers.WP.Proof.Geometry.PositiveConeAngles

noncomputable section
open Set InnerProductGeometry
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

def mappedVertexAngle {n : ℕ} (p : Fin n → ℂ) (L : Fin n → ℂ →ₗ[ℝ] ℂ)
    (i a b : Fin n) : ℝ := angle (L i (p a - p i)) (L i (p b - p i))

def mappedFanAngleA {m : ℕ} (p : Fin (m + 3) → ℂ) (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ)
    (i : Fin (m + 1)) : ℝ := mappedVertexAngle p L 0 i.castSucc.succ i.succ.succ

def mappedFanAngleB {m : ℕ} (p : Fin (m + 3) → ℂ) (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ)
    (i : Fin (m + 1)) : ℝ := mappedVertexAngle p L i.castSucc.succ 0 i.succ.succ

def mappedFanAngleC {m : ℕ} (p : Fin (m + 3) → ℂ) (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ)
    (i : Fin (m + 1)) : ℝ := mappedVertexAngle p L i.succ.succ 0 i.castSucc.succ

def mappedPolygonAngleSum {m : ℕ} (p : Fin (m + 3) → ℂ)
    (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ) : ℝ :=
  mappedVertexAngle p L 0 1 (Fin.last (m + 2)) +
  mappedVertexAngle p L (Fin.last (m + 2)) 0 (Fin.last (m + 1)).castSucc +
  ∑ j : Fin (m + 1), mappedVertexAngle p L j.castSucc.succ j.castSucc.castSucc j.succ.succ

theorem sum_mappedFanAngleA {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ)
    (hL : ∀ i, Function.Injective (L i)) :
    ∑ i, mappedFanAngleA p L i = mappedVertexAngle p L 0 1 (Fin.last (m + 2)) :=
  sum_adjacent_mapped_angles (ray p) (L 0) (hL 0) (rays_orientation_pos hp)

theorem middle_mappedFan_angles {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ)
    (hL : ∀ i, Function.Injective (L i)) (i : Fin m) :
    mappedFanAngleB p L i.succ + mappedFanAngleC p L i.castSucc =
      mappedVertexAngle p L i.succ.castSucc.succ i.succ.castSucc.castSucc i.succ.succ.succ := by
  let prev : Fin (m + 3) := ⟨i.val + 1, by omega⟩
  let curr : Fin (m + 3) := ⟨i.val + 2, by omega⟩
  let next : Fin (m + 3) := ⟨i.val + 3, by omega⟩
  have hprev : finRotate (m + 3) prev = curr :=
    rotate_castSucc (⟨i.val + 1, by omega⟩ : Fin (m + 2))
  have hcurr : finRotate (m + 3) curr = next :=
    rotate_castSucc (⟨i.val + 2, by omega⟩ : Fin (m + 2))
  have hab : 0 < cross (p next - p curr) (p 0 - p curr) := by
    have h := hp curr 0 (by intro he; have := congrArg Fin.val he; dsimp [curr] at this; omega)
      (by rw [hcurr]; intro he; have := congrArg Fin.val he; dsimp [next] at this; omega)
    simpa only [hcurr, orient] using h
  have hbc : 0 < cross (p 0 - p curr) (p prev - p curr) := by
    have h := hp prev 0 (by intro he; have := congrArg Fin.val he; dsimp [prev] at this; omega)
      (by rw [hprev]; intro he; have := congrArg Fin.val he; dsimp [curr] at this; omega)
    rw [hprev, orient_cyclic] at h
    exact h
  have hac : 0 < cross (p next - p curr) (p prev - p curr) := by
    have h := hp prev next
      (by intro he; have := congrArg Fin.val he; dsimp [prev, next] at this; omega)
      (by rw [hprev]; intro he; have := congrArg Fin.val he; dsimp [curr, next] at this; omega)
    rw [hprev, orient_cyclic] at h
    exact h
  have he := angle_map_eq_add_of_cross_pos (L curr) (hL curr)
    (p next - p curr) (p 0 - p curr) (p prev - p curr) hab hbc hac
  change angle (L curr (p 0 - p curr)) (L curr (p next - p curr)) +
    angle (L curr (p 0 - p curr)) (L curr (p prev - p curr)) =
      angle (L curr (p prev - p curr)) (L curr (p next - p curr))
  rw [angle_comm (L curr (p 0 - p curr)) (L curr (p next - p curr)), ← he, angle_comm]

theorem sum_mapped_fan_angles {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ)
    (hL : ∀ i, Function.Injective (L i)) :
    ∑ i, (mappedFanAngleA p L i + mappedFanAngleB p L i + mappedFanAngleC p L i) =
      mappedPolygonAngleSum p L := by
  let V : Fin (m + 1) → ℝ := fun j =>
    mappedVertexAngle p L j.castSucc.succ j.castSucc.castSucc j.succ.succ
  have hsplit : ∀ i : Fin m,
      mappedFanAngleB p L i.succ + mappedFanAngleC p L i.castSucc = V i.succ :=
    middle_mappedFan_angles hp L hL
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mappedFanAngleA hp L hL,
    Fin.sum_univ_succ (mappedFanAngleB p L), Fin.sum_univ_castSucc (mappedFanAngleC p L)]
  unfold mappedPolygonAngleSum
  rw [Fin.sum_univ_succ V]
  have he : (∑ i : Fin m, mappedFanAngleB p L i.succ) +
      ∑ i : Fin m, mappedFanAngleC p L i.castSucc = ∑ i : Fin m, V i.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsplit i)
  change _ = _ + _ + (V 0 + ∑ i : Fin m, V i.succ)
  have hB : mappedFanAngleB p L 0 = V 0 := rfl
  have hC : mappedFanAngleC p L (Fin.last m) =
      mappedVertexAngle p L (Fin.last (m + 2)) 0 (Fin.last (m + 1)).castSucc := rfl
  rw [hB, hC]
  linarith only [he]

theorem mappedPolygonAngleSum_eq_sum_cyclic {m : ℕ} (p : Fin (m + 3) → ℂ)
    (L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ) :
    mappedPolygonAngleSum p L = ∑ i, mappedVertexAngle p L i
      ((finRotate (m + 3)).symm i) (finRotate (m + 3) i) := by
  let F : Fin (m + 3) → ℝ := fun i => mappedVertexAngle p L i
    ((finRotate (m + 3)).symm i) (finRotate (m + 3) i)
  have hinv (i : Fin (m + 2)) :
      (finRotate (m + 3)).symm i.succ = i.castSucc := by
    apply (finRotate (m + 3)).injective
    rw [Equiv.apply_symm_apply, rotate_castSucc]
  have hzero : (finRotate (m + 3)).symm 0 = Fin.last (m + 2) := by
    apply (finRotate (m + 3)).injective
    rw [Equiv.apply_symm_apply, finRotate_last]
  have h₀ : F 0 = mappedVertexAngle p L 0 1 (Fin.last (m + 2)) := by
    simp only [F, hzero, finRotate_apply_zero, mappedVertexAngle]
    exact angle_comm _ _
  have hlast : F (Fin.last (m + 1)).succ =
      mappedVertexAngle p L (Fin.last (m + 2)) 0 (Fin.last (m + 1)).castSucc := by
    dsimp only [F]
    rw [hinv]
    change mappedVertexAngle p L (Fin.last (m + 2)) _ _ = _
    rw [show finRotate (m + 3) (Fin.last (m + 1)).succ = 0 from finRotate_last]
    exact angle_comm _ _
  have hmid (i : Fin (m + 1)) : F i.castSucc.succ =
      mappedVertexAngle p L i.castSucc.succ i.castSucc.castSucc i.succ.succ := by
    dsimp only [F]
    rw [hinv]
    rw [show finRotate (m + 3) i.castSucc.succ = i.succ.succ from
      rotate_castSucc i.succ]
  change _ = ∑ i, F i
  rw [Fin.sum_univ_succ F, Fin.sum_univ_castSucc, h₀, hlast]
  simp_rw [hmid]
  unfold mappedPolygonAngleSum
  ring

end WP.Geometry.HyperbolicGaussBonnet
