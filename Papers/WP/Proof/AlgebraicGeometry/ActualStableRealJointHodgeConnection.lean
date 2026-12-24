import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTracePower

/-! The partition connection transforms under every isomorphism of the actual Hodge frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

open Realization Matrix

def connection : Mat (Model d) :=
  let _ := U.sheetsFintype i z
  Neg.neg (∑ a : U.Sheets i z, (U.weight i z a z.val : ℂ) • U.maurer i z a)

theorem connection_degree (r s : Fin 4) :
    U.connection i z r s ∈ ⋀[ℂ]^1 (Model d →L[ℂ] ℂ) := by
  let _ := U.sheetsFintype i z
  simp only [connection,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (U.maurer_degree i z a r s))

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "R" => restrict (fderiv ℂ (e.branch.change : Model d → Model d) v)

theorem maurer_change (b : U.Sheets e.j y) :
    U.maurer e.i x (U.relabel e h b) =
      m g + (g).coeff * (R).mapMatrix (U.maurer e.j y b) * (g).back := by
  let f := (U.arrow e.j y b).gauge.pull (φ := e.branch.change) (u := v) (change_analytic e h)
  let a := (U.arrow e.i x (U.relabel e h b)).gauge
  have he : ∀ᶠ t in 𝓝 v, (g).frame t * f.frame t = a.frame t :=
    (U.relabel_frame e h b).mono fun _ ht => ht.symm
  have hb : a.back = f.back * (g).back := by
    rw [edge_back g f a he,mul_assoc,Gauge.cancel,mul_one]
  have hp : (R).mapMatrix (U.maurer e.j y b) = m f := by
    unfold maurer m
    rw [map_mul,diff_pull (change_analytic e h),back_pull (change_analytic e h)]
  rw [hp,add_comm,← sub_eq_iff_eq_add,maurer,edge_diff g f a he,hb]
  simp only [m,mul_assoc]

theorem connection_change :
    U.connection e.i x =
      (g).coeff * (R).mapMatrix (U.connection e.j y) * (g).back - m g := by
  let _ := U.sheetsFintype e.i x
  let _ := U.sheetsFintype e.j y
  let ρ := fun b => (U.weight e.j y b (target e h).val : ℂ)
  have he : ∑ b, ρ b = 1 := by
    unfold ρ
    rw [← Complex.ofReal_sum,(U.partition e.j y).self_of_nhds,Complex.ofReal_one]
  have hw (b) : (U.weight e.i x (U.relabel e h b) (source e h).val : ℂ) = ρ b :=
    congrArg Complex.ofReal (U.relabel_weight e h b).eq_of_nhds
  unfold connection
  dsimp only
  rw [← (U.relabel e h).sum_comp (fun a =>
    (U.weight e.i x a (source e h).val : ℂ) • U.maurer e.i x a)]
  simp only [hw,maurer_change,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,
    he,one_smul,map_neg,map_sum,map_smul,mul_neg,neg_mul,Finset.mul_sum,
    Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rw [neg_add,add_comm,sub_eq_add_neg]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
