import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskUniformizer
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePoleExtension

/-! Analytic factorization of a uniformizer and the punctured parameter disk. -/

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

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open WP.AlgebraicGeometry.CurveGenus SignedDegree
variable {w : X} (T : Parameter p V w)

theorem read_restrict (a : U ≤ V) (t : Γ(X,V)) (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    D.readOn (SignedDegree.restrict a t) x = D.readOn t x := by
  rw [D.readOn_eq _ h,D.readOn_eq _ (h.trans ((D.point x).preimage_mono a))]
  exact Deligne.Coefficients.evaluation_restrict _ h a t

theorem read_basic (t : Γ(X,U)) (h : D.readOn t x ≠ 0) :
    ⊤ ≤ D.point x ⁻¹ᵁ X.basicOpen t := by
  have hm : (D.point x).app U t ≠ 0 := by
    intro he
    apply h
    unfold readOn
    split
    · rename_i hx
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((D.point x).appLE U ⊤ hx t) = 0
      rw [Scheme.Hom.appLE,ConcreteCategory.comp_apply,he,map_zero,map_zero]
    rfl
  intro y _
  rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  exact (Deligne.Split.open_point (D.point x) t).mpr hm

theorem extract_unit (h : D.point 0 = T.s) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      (∀ z, D.readOn T.t z = z * v z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ⊤ ≤ D.point z ⁻¹ᵁ (T.W ⊓ V) := by
  obtain ⟨ht,hn⟩ := D.uniformizer T h
  let f := D.readOn T.t
  let v := dslope f 0
  have hv : AnalyticAt ℂ v 0 := by
    obtain ⟨q,hq⟩ := D.analytic_readOn T.t (mem_closedBall_self D.pos.le)
      (show ⊤ ≤ D.point 0 ⁻¹ᵁ T.W from h.symm ▸ T.inside)
    exact ⟨q.fslope,hq.has_fpower_series_dslope_fslope⟩
  have hc : v 0 ≠ 0 := by rwa [show v 0 = deriv f 0 from dslope_same _ _]
  have hf : ∀ z, D.readOn T.t z = z * v z := by
    intro z
    simpa only [sub_zero,smul_eq_mul,ht] using (sub_smul_dslope (D.readOn T.t) 0 z).symm
  refine ⟨v,hv,hc,hf,?_⟩
  filter_upwards [hv.continuousAt.eventually_ne hc] with z hz hz'
  rw [← T.complement]
  exact D.read_basic T.t (by rw [hf]; exact mul_ne_zero hz' hz)

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
