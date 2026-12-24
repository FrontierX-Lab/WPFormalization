import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeResidue

/-! Independent first-order smoothing with all other nodes liftable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


open TrivSqZeroExt SocleLift.Smoothing
open scoped DualNumber

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of ℂ[ε])
local notation "red" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (fstHom ℂ ℂ ℂ)))
local notation "o" => IsLocalRing.closedPoint ℂ

private theorem selected_dual_local : IsLocalRing ℂ[ε] := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : a.fst = 0
  · right
    rw [isUnit_iff_isUnit_fst, fst_sub, h, sub_zero, fst_one]
    exact isUnit_one
  exact Or.inl (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))

private theorem selected_dual_artin : IsArtinianRing ℂ[ε] := by
  let f : ℂ[ε] →ₗ[ℂ] ℂ × ℂ := {
    toFun x := (x.fst,x.snd)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let : Module.Finite ℂ ℂ[ε] := Module.Finite.of_injective f
    (fun a b h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  exact IsArtinianRing.of_finite ℂ _

/-- Any chosen node of an original complex stable marked curve can be smoothed
to first order. The resulting deformation admits no section through that node. -/
theorem independent_node {g n : ℕ} (F : StableMarkedCurveFamily K g n)
    (z : K ⟶ F.prestable.curve) (hz : z ≫ F.prestable.projection = 𝟙 _)
    (hn : ¬ SmoothAt F.prestable.projection (z o)) :
    ∃ (L : StableMarkedCurveFamily D g n) (b : F.prestable.curve ⟶ L.prestable.curve),
      IsPullback b F.prestable.projection L.prestable.projection (red) ∧
      (∀ i, F.prestable.marks i ≫ b = red ≫ L.prestable.marks i) ∧
      (¬ ∃ t : D ⟶ L.prestable.curve, red ≫ t = z ≫ b ∧ t ≫ L.prestable.projection = 𝟙 _) ∧
      ∀ y : K ⟶ F.prestable.curve, y ≫ F.prestable.projection = 𝟙 _ →
        ¬ SmoothAt F.prestable.projection (y o) → y o ≠ z o →
          ∃ t, red ≫ t = y ≫ b ∧ t ≫ L.prestable.projection = 𝟙 _ := by
  let p := F.prestable.projection
  have h₀ : pullback.fst p (𝟙 _) ≫ p = pullback.snd p (𝟙 _) := by
    rw [pullback.condition,Category.comp_id]
  have h := atWorstNodal_transport (asIso (pullback.fst p (𝟙 _))) p h₀
    (F.prestable.geometricFibres ℂ (𝟙 _)).nodal
  obtain ⟨N⟩ := (h (z o)).resolve_left hn
  let _ := selected_dual_local
  let _ := selected_dual_artin
  let ρ := (fstHom ℂ ℂ ℂ).toRingHom
  let σ := algebraMap ℂ ℂ[ε]
  have hρ : ρ.comp σ = RingHom.id ℂ := rfl
  have hs : Function.Surjective ρ := fun x => ⟨σ x,rfl⟩
  have hm := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)
  have he : (ε : ℂ[ε]) ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (congrArg TrivSqZeroExt.snd h)
  have hk : ε ∈ IsLocalRing.maximalIdeal ℂ[ε] := by
    rw [← hm]
    exact RingHom.mem_ker.mpr (DualNumber.fst_eps)
  have hk' (x : ℂ[ε]) (hx : x ∈ IsLocalRing.maximalIdeal ℂ[ε]) : x * ε = 0 := by
    have hf : x.fst = 0 := RingHom.mem_ker.mp (show x ∈ RingHom.ker ρ by rwa [hm])
    ext <;> simp [fst_mul,snd_mul,hf]
  have hI : IsLocalRing.maximalIdeal ℂ[ε] = Ideal.span ({ε} : Set ℂ[ε]) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk))
    intro x hx
    have hf : x.fst = 0 := RingHom.mem_ker.mp (show x ∈ RingHom.ker ρ by rwa [hm])
    apply Ideal.mem_span_singleton.mpr
    refine ⟨inl x.snd,?_⟩
    rw [mul_comm]
    ext <;> simp [fst_mul,snd_mul,hf]
  exact independent_residue σ ρ hρ ε he hk hk' hI F z hz N hn

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
