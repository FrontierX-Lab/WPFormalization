import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchPotential
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover

/-! A closed relative curvature for the given Hermitian cotangent metric. -/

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

namespace System

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))


local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

theorem exists_curvature :
    ∃ K : Relative.Curvature (U), ∀ i z, z ∈ closedBall (0 : ℂ) (S.disk i).r →
      ∀ u v, coefficients (K.form i) u v (x,z) =
        readMetric m (S.patch i).i (L i) (x,z) u v := by
  choose f hf hf' using fun i => (S.patch i).potential R hx he hY hZ m
  let J := Hermitian.J d
  have hJ (u : Model d) : J (J u) = -u := by
    change Complex.I • Complex.I • u = -u
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  refine ⟨⟨fun i => extDeriv (dc (prodJ J) (f i)),?_,?_⟩,?_⟩
  · intro i
    rw [read_hessian _ (hf i)]
    exact hessian_closed (product_neg hJ) (hf i)
  · intro i j z hz u v
    rw [read_hessian _ (hf i),read_hessian _ (hf j)]
    have hd := (Motion.expand i j hz).1
    obtain ⟨ht,_⟩ := (S.disk i).moves (S.disk j) hd
    rw [hf' i z (ball_subset_closedBall hd.1)]
    refine ((S.patch i).match_metric R hx he hY hZ (S.patch j) m hd u v).trans ?_
    have heq : ((U).change i j).F (x,z) = (x,(S.disk i).transfer (S.disk j) z) :=
      (S.motion R hx he hY hZ).shift_at i j hd
    have hh : ∀ a b, hessian (prodJ J) (f j) a b (((U).change i j).F (x,z)) =
        readMetric m (S.patch j).i (L j) (((U).change i j).F (x,z)) a b := by
      rw [heq]
      exact hf' j _ (ball_subset_closedBall ht)
    exact (hh _ _).symm
  · intro i z hz u v
    change coefficients (extDeriv (dc (prodJ J) (f i))) _ _ _ = _
    rw [read_hessian _ (hf i)]
    exact hf' i z hz u v
end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
