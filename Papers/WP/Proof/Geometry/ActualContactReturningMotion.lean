import Papers.WP.Proof.Geometry.ActualContactFrontPhysicalPaths

/-! A returning bridge has its terminal foot on the same physical waist
after an intrinsic deck translate, with the exact period position. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification

variable (Γ : Subgroup SL(2, ℝ))

/-- A reversal of the original bridge, even in a different lift, reaches
the same advancing terminal endpoint after projection. -/
theorem retractingContactBridge_reverse_endpoint
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b) (ell : ℝ)
    (h : ∀ t, OrbitSurface.projection Γ (b t) = OrbitSurface.projection Γ (a (ell - t)))
    (s : unitInterval) :
    retractingContactBridge Γ b hb ell (0,s) = retractingContactBridge Γ a ha ell (ell,s) := by
  change OrbitSurface.projection Γ (b (ell*(s : ℝ)/2+(1-(s : ℝ))*0)) =
    OrbitSurface.projection Γ (a (ell*(s : ℝ)/2+(1-(s : ℝ))*ell))
  rw [h]
  congr 2
  ring

/-- The terminal point of the same returning waist has an exact interior
period parameter at every advancing time, reducing the physical foot
difference modulo one actual deck period. -/
theorem exists_advancingWaist_returning_endpoint
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hΓ : A ∈ Γ)
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (u v ell : ℝ) (hEll : 0 < ell)
    (hLeft : hyperbolicAxis A hA u = a 0)
    (hRight : hyperbolicAxis A hA v = b 0)
    (hClosest : ∀ w, ell ≤ dist (hyperbolicAxis A hA w) (b ell))
    (hMirror : ∀ t, OrbitSurface.projection Γ (b t) = OrbitSurface.projection Γ (a (ell - t)))
    (hDistinct : OrbitSurface.projection Γ (a 0) ≠ OrbitSurface.projection Γ (a ell))
    (hSide : (axialFermiChart A hA (a ell)).1 = (axialFermiChart A hA (b ell)).1) :
    ∃ t ∈ Ioo 0 (translationLength A), ∀ s,
      advancingWaist Γ A hA ((axialFermiChart A hA (a ell)).1/2) u (t,s) =
        retractingContactBridge Γ a ha ell (ell,s) := by
  let w := translationLength A
  have hw : 0 < w := translationLength_pos A hA
  let t := toIcoMod hw 0 (v-u)
  let r := (axialFermiChart A hA (a ell)).1/2
  have hₜ := toIcoMod_mem_Ico' hw (v-u)
  have hρ : r = (axialFermiChart A hA (b ell)).1/2 := congrArg (fun x : ℝ => x/2) hSide
  have hT (s : unitInterval) : advancingWaist Γ A hA r u (t,s) =
      retractingContactBridge Γ a ha ell (ell,s) := by
    calc
      _ = advancingWaist Γ A hA r u (v-u,s) :=
        (advancingWaist_period Γ A hA hΓ r u s).sub_zsmul_eq (toIcoDiv hw 0 (v-u))
      _ = advancingWaist Γ A hA r v (0,s) := by
        change OrbitSurface.projection Γ ((axialFermiChart A hA).symm
          (r*(s : ℝ),(u+(v-u))/w)) =
            OrbitSurface.projection Γ ((axialFermiChart A hA).symm (r*(s : ℝ),(v+0)/w))
        rw [show u+(v-u) = v by ring,add_zero]
      _ = retractingContactBridge Γ b hb ell (0,s) := by
        rw [hρ]
        exact advancingWaist_first_contact_endpoint Γ A hA b hb v ell hEll hRight hClosest s
      _ = _ := retractingContactBridge_reverse_endpoint Γ a b ha hb ell hMirror s
  refine ⟨t,⟨?_,hₜ.2⟩,hT⟩
  refine lt_of_le_of_ne hₜ.1 (fun h => hDistinct ?_)
  have he := hT 0
  rw [← h,advancingWaist_start,retractingContactBridge_start,add_zero,hLeft] at he
  exact he

end WP.V5.Stage1.FermiCollar
