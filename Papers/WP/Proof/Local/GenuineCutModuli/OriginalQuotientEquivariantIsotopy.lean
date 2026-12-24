import Papers.WP.Proof.Geometry.HyperbolicLiftVariation
import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations

/-! Lifts of an original quotient isotopy commute with every literal deck
transformation, keeping a pre-existing based marking unchanged. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Function Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.V5.Local.FN

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

local notation "π" => OrbitSurface.projection Δ

private def originalIsotopyLift
    (h : I → OrbitSurface Δ ≃ₜ OrbitSurface Δ)
    (hc : Continuous (fun p : I × OrbitSurface Δ => h p.1 p.2))
    (h₀ : h 0 = Homeomorph.refl (OrbitSurface Δ)) : C(I × ℍ, ℍ) :=
  let F : C(I × ℍ, OrbitSurface Δ) :=
    ⟨fun p => h p.1 (π p.2),hc.comp (continuous_fst.prodMk
      ((OrbitSurface.continuous_projection Δ).comp continuous_snd))⟩
  (OrbitSurface.projection_isCoveringMap Δ).liftHomotopy F (ContinuousMap.id ℍ)
    (fun z => congrArg (fun e : OrbitSurface Δ ≃ₜ OrbitSurface Δ => e (π z)) h₀)

private theorem originalIsotopyLift_projection
    (h : I → OrbitSurface Δ ≃ₜ OrbitSurface Δ)
    (hc : Continuous (fun p : I × OrbitSurface Δ => h p.1 p.2))
    (h₀ : h 0 = Homeomorph.refl (OrbitSurface Δ)) (t : I) (z : ℍ) :
    π (originalIsotopyLift Δ h hc h₀ (t,z)) = h t (π z) := by
  unfold originalIsotopyLift
  exact congrFun ((OrbitSurface.projection_isCoveringMap Δ).liftHomotopy_lifts _ _ _) (t,z)

private theorem originalIsotopyLift_zero
    (h : I → OrbitSurface Δ ≃ₜ OrbitSurface Δ)
    (hc : Continuous (fun p : I × OrbitSurface Δ => h p.1 p.2))
    (h₀ : h 0 = Homeomorph.refl (OrbitSurface Δ)) (z : ℍ) :
    originalIsotopyLift Δ h hc h₀ (0,z) = z := by
  unfold originalIsotopyLift
  exact (OrbitSurface.projection_isCoveringMap Δ).liftHomotopy_zero _ _ _ z

/-- The lift of a genuine original quotient isotopy, based at the identity,
is jointly continuous in both directions and commutes with the whole deck
group at every time. -/
theorem exists_original_quotient_isotopy_lift_commutes_with_deck
    (h : I → OrbitSurface Δ ≃ₜ OrbitSurface Δ)
    (h₀ : h 0 = Homeomorph.refl (OrbitSurface Δ))
    (hc : Continuous (fun p : I × OrbitSurface Δ => h p.1 p.2))
    (hi : Continuous (fun p : I × OrbitSurface Δ => (h p.1).symm p.2)) :
    ∃ F : I → (ℍ ≃ₜ ℍ),
      F 0 = Homeomorph.refl ℍ ∧
      Continuous (fun p : I × ℍ => F p.1 p.2) ∧
      Continuous (fun p : I × ℍ => (F p.1).symm p.2) ∧
      (∀ t z, π (F t z) = h t (π z)) ∧
      ∀ (a : Δ) t z, F t (a • z) = a • F t z := by
  let h' (t : I) := (h t).symm
  have h₀' : h' 0 = Homeomorph.refl (OrbitSurface Δ) := congrArg Homeomorph.symm h₀
  let A := originalIsotopyLift Δ h hc h₀
  let B := originalIsotopyLift Δ h' hi h₀'
  have hA := originalIsotopyLift_projection Δ h hc h₀
  have hB := originalIsotopyLift_projection Δ h' hi h₀'
  have hAz := originalIsotopyLift_zero Δ h hc h₀
  have hBz := originalIsotopyLift_zero Δ h' hi h₀'
  have hInverse (f g : C(I × ℍ, ℍ)) (u v : I → OrbitSurface Δ ≃ₜ OrbitSurface Δ)
      (hF : ∀ t z, π (f (t,z)) = u t (π z)) (hG : ∀ t z, π (g (t,z)) = v t (π z))
      (hf : ∀ z, f (0,z) = z) (hg : ∀ z, g (0,z) = z)
      (hvu : ∀ t z, v t (u t z) = z) (t : I) (z : ℍ) : g (t,f (t,z)) = z := by
    let F (s : I) := g (s,f (s,z))
    have hFcont : Continuous F := g.continuous.comp (continuous_id.prodMk
      (f.continuous.comp (continuous_id.prodMk continuous_const)))
    have hEq : π ∘ F = π ∘ (fun _ : I => z) := by
      funext s
      change π (g (s,f (s,z))) = π z
      rw [hG,hF,hvu]
    have hAt : F 0 = z := by change g (0,f (0,z)) = z; rw [hf,hg]
    exact congrFun ((OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq
      hFcont continuous_const hEq 0 hAt) t
  let F (t : I) : ℍ ≃ₜ ℍ :=
    { toFun := fun z => A (t,z)
      invFun := fun z => B (t,z)
      left_inv := hInverse A B h h' hA hB hAz hBz (fun t => (h t).symm_apply_apply) t
      right_inv := hInverse B A h' h hB hA hBz hAz (fun t => (h t).apply_symm_apply) t
      continuous_toFun := A.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := B.continuous.comp (continuous_const.prodMk continuous_id) }
  refine ⟨F,Homeomorph.ext hAz,A.continuous,B.continuous,hA,?_⟩
  intro a t z
  let U (s : I) := A (s,a • z)
  let V (s : I) := a • A (s,z)
  have hE : π ∘ U = π ∘ V := by
    funext s
    change π (A (s,a • z)) = π (a • A (s,z))
    rw [OrbitSurface.projection_smul Δ a,hA,hA,OrbitSurface.projection_smul Δ a]
  have hStart : U 0 = V 0 := by change A (0,a • z) = a • A (0,z); rw [hAz,hAz]
  exact congrFun ((OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq
    (A.continuous.comp (continuous_id.prodMk continuous_const))
    ((continuous_const_smul (a : SL(2,ℝ))).comp
      (A.continuous.comp (continuous_id.prodMk continuous_const))) hE 0 hStart) t

end WP.V5.Local.MarkedReference
