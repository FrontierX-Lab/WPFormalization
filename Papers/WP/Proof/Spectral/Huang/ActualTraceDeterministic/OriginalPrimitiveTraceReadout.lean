import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Reindexing the original physical hyperbolic repetitions to the actual
short primitive catalogue used by the geometric orbital statistic. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral
open Set
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "SourceCusps" => ClassicalWPTypeSource.sourceCusps
  (ClassicalWPSource.typeData W g n hs) X

/-- The same untruncated real series of native unoriented repetitions is
exactly the previously declared original finite orbital statistic. -/
theorem actual_unoriented_repetition_series_eq_original_orbital
    (f : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hSupp : ∀ u > T, f u = 0) :
    let C := SourceCusps
    let _ := C.free
    (∑' p : Classes.Primitive C.lift.group × ℕ,
      Classes.length C.lift.group p.1 /
        Real.sinh ((((p.2:ℝ)+1)*Classes.length C.lift.group p.1)/2) *
          f (((p.2:ℝ)+1)*Classes.length C.lift.group p.1)) =
      huangPrimitiveOrbital H X f T := by
  intro C
  let _ := C.free
  classical
  let S := (A.model g n X).surface
  let e : H.Primitive g n X ≃ Classes.Primitive C.lift.group :=
    (A.primitiveEquiv g n X).trans
      (WP.V5.Stage1.CoherentLift.primitiveEquiv S (hc g n X) (A.model g n X).curves C.lift)
  have hLen (γ : H.Primitive g n X) : Classes.length C.lift.group (e γ) = H.length γ := by
    exact (primitiveEquiv_length S (hc g n X) (A.model g n X).curves C.lift
      (A.primitiveEquiv g n X γ)).trans (A.length_eq g n X γ)
  let R (p : H.Primitive g n X × ℕ) :=
    H.length p.1 / Real.sinh ((((p.2:ℝ)+1)*H.length p.1)/2) *
      f (((p.2:ℝ)+1)*H.length p.1)
  let U := H.shortPrimitive X T
  let N (γ : H.Primitive g n X) := ⌊T/H.length γ⌋₊
  let J (γ : H.Primitive g n X) : Finset (H.Primitive g n X × ℕ) :=
    (Finset.range (N γ)).image (fun m => (γ,m))
  have hJ {γ : H.Primitive g n X} {m : ℕ} :
      (γ,m) ∈ J γ ↔ m < N γ := by simp [J]
  have hNonzero (p : H.Primitive g n X × ℕ) (hp : p ∉ U.biUnion J) : R p = 0 := by
    have hP : T < ((p.2:ℝ)+1)*H.length p.1 := by
      by_contra! h
      have hℓ := H.length_pos p.1
      have hOne : (1:ℝ) ≤ (p.2:ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) p.2]
      have hL : H.length p.1 ≤ T := (le_mul_of_one_le_left hℓ.le hOne).trans h
      have hCut : p.2 + 1 ≤ N p.1 := by
        apply (Nat.le_floor_iff (div_nonneg hT hℓ.le)).mpr
        have he := (le_div_iff₀ hℓ).mpr h
        simpa only [Nat.cast_add,Nat.cast_one] using he
      exact hp (Finset.mem_biUnion.mpr ⟨p.1,(H.mem_shortPrimitive X T p.1).mpr hL,
        hJ.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self p.2) hCut)⟩)
    simp only [R,hSupp _ hP,mul_zero]
  have hDisjoint : (↑U : Set (H.Primitive g n X)).PairwiseDisjoint J := by
    intro γ _ δ _ hne
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨m,_,hm⟩ := Finset.mem_image.mp hp
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst (hm.trans hk.symm))
  have hRead (γ : H.Primitive g n X) :
      (∑ p ∈ J γ, R p) =
      ∑ k ∈ Finset.Icc 1 (N γ),
        H.length γ*f ((k:ℝ)*H.length γ)/Real.sinh ((k:ℝ)*H.length γ/2) := by
    unfold J
    rw [Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
    refine Finset.sum_bij (fun m _ => m+1) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩
    · intro m _ k _ he
      exact Nat.succ.inj he
    · intro k hk
      have hp := Finset.mem_Icc.mp hk
      refine ⟨k-1,Finset.mem_range.mpr (by omega),?_⟩
      omega
    · intro m hm
      simp only [R,Nat.cast_add,Nat.cast_one]
      ring
  change (∑' p : Classes.Primitive C.lift.group × ℕ,
    Classes.length C.lift.group p.1 /
      Real.sinh ((((p.2:ℝ)+1)*Classes.length C.lift.group p.1)/2) *
        f (((p.2:ℝ)+1)*Classes.length C.lift.group p.1)) = _
  calc
    _ = ∑' p, R p := by
      rw [← (e.prodCongr (Equiv.refl ℕ)).tsum_eq]
      apply tsum_congr
      intro p
      have he : (e.prodCongr (Equiv.refl ℕ)) p = (e p.1,p.2) := rfl
      rw [he]
      dsimp only [R]
      rw [hLen]
    _ = ∑ p ∈ U.biUnion J, R p := tsum_eq_sum hNonzero
    _ = ∑ γ ∈ U, ∑ p ∈ J γ, R p := Finset.sum_biUnion hDisjoint
    _ = _ := Finset.sum_congr rfl (fun γ _ => hRead γ)

end WP.V5.AmbientSpectral
