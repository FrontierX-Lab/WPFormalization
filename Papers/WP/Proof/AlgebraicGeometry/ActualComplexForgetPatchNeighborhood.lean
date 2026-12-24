import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchCollar
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterTube

/-! Recover moving disk parameters on the total curve from convergence in an affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Patch

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H₀" => familyPoint D R hx he hY hZ


theorem disk_neighborhood {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (G : Model d → Point (P.family j).family.prestable.curve → Prop)
    (h : ∀ᶠ w in 𝓝 (x, z), G w.1 ((H₀) w)) :
    ∃ (T : Scheme.{0}) (_ : IsAffine T) (u : T ⟶ (P.family j).family.prestable.curve)
      (_ : IsOpenImmersion u) (b : Point T), b ≫ u = (H₀) (x, z) ∧
      ∀ (l : Filter (Model d)), l ≤ 𝓝 x → ∀ c : Model d → Rational (u ≫
          (P.family j).family.prestable.projection ≫ (P.family j).ground),
        PointLimit (fun i => (c i).val) l b →
        (∀ᶠ i in l, (c i).val ≫ u ≫
          (P.family j).family.prestable.projection = (P j).coordinates.point i) →
        ∀ᶠ i in l, G i ((c i).val ≫ u) := by
  obtain ⟨T,hT,u,hu,A,m,hm,_,_,hg⟩ := D.neighborhood R hx he hY hZ hz
  refine ⟨T,hT,u,hu,_,hg.self_of_nhds.2,?_⟩
  intro l hl c hc hb
  obtain ⟨ht,he'⟩ := A.recovers_limit hg.self_of_nhds.1 hc
    (Eventually.of_forall fun i => (c i).property)
  let v := fun i => A.read (c i).val
  let w := m.symm ∘ v
  have hi : Tendsto w l (𝓝 (x, z)) := by
    simpa only [m.left_inv hm] using
      (m.symm.continuousAt (m.map_source hm)).tendsto.comp ht
  have hf := (continuous_fst.tendsto (x, z)).comp hi
  filter_upwards [hi.eventually h,hi.eventually hg,ht.eventually
    (m.open_target.eventually_mem (m.map_source hm)),he',hb,
    hi.eventually (D.family_base R hx he hY hZ hz),
    hf.eventually ((P j).coordinates.isOpen.eventually_mem hx),
    ((P j).coordinates.isOpen.eventually_mem hx).filter_mono hl] with i h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hw : (c i).val ≫ u = (H₀) (w i) := by
    have hi' : m (w i) = v i := m.right_inv h₂
    rw [← h₁.2,hi']
    exact congrArg (· ≫ u) h₃.2
  have hf' : (w i).1 = i := by
    apply (P j).coordinates.injOn h₆ h₇
    rw [Function.comp_apply,← h₅,← hw,Category.assoc,h₄]
  rw [hw]
  rw [hf'] at h₀
  exact h₀

end Patch
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
