import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapDelete

/-! Equal classifying maps on a higher-dimensional chart induce the same alternating forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}


open Transfer

variable {d k : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) {i j : Index Y}
local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R

theorem agree {e : ℕ} {f h : RealModel e → V} {x : RealModel e} (w : (D).forms k)
    (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (hi : f x ∈ (D).chart i) (hj : h x ∈ (D).chart j)
    (he : ∀ᶠ z in 𝓝 x, Nonempty (P.curve i ((c) (f z)) ⟶ P.curve j ((c) (h z)))) :
    (w.val i (f x)).compContinuousLinearMap (fderiv ℝ f x) =
    (w.val j (h x)).compContinuousLinearMap (fderiv ℝ h x) := by
  obtain ⟨L,hc,h₀,hL⟩ := exists_compact_subset (P j).coordinates.isOpen hj
  let I := Pieces.Fibre R i j ((c) (f x)) L
  let _ : Finite I := fibre_finite R hi hc hL
  choose a ha hb hz hu using fun b : I => Forget.Fibre.realizes_branch R hi hL b
  have ha' (b : I) := ((D).smooth (a b)).contDiffAt (((D).overlapOpen _).mem_nhds (hz b))
  have hf' := ((c).continuousAt.comp hf.continuousAt)
  have hv : ∀ᶠ y in 𝓝 x, ∃ b : I, ((D).arrow (a b) ∘ f) y = h y := by
    filter_upwards [he,hf'.eventually ((P i).coordinates.isOpen.eventually_mem hi),
      ((c).continuousAt.comp hh.continuousAt).eventually (mem_interior_iff_mem_nhds.mp h₀),
      hf'.eventually (branches_cover R hi hc hL),hf'.eventually (eventually_all.mpr hu)]
      with t ht ht' ht'' ht''' hv
    obtain ⟨u,hh',_⟩ := realizes_iso R ht' (hL ht'') ht.some
    obtain ⟨b,he'⟩ := ht''' ((c) (h t),u) ⟨ht'',hh'.1,hh'.2.1⟩
    refine ⟨b,?_⟩
    change (c).symm ((a b).branch.change ((c) (f t))) = h t
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (hv b).trans (congrArg Prod.fst he').symm
  obtain ⟨b,hy,hm⟩ := pick (fun b => (D).arrow (a b) ∘ f) h x
    (fun b => (ha' b).comp x hf) hh hv
  rw [← hm,fderiv_comp x ((ha' b).differentiableAt (by simp))
    (hf.differentiableAt (by simp)),← hy,← ha b,← hb b]
  exact congrArg (fun z : OpenSmoothChartArrows.ModelForm (V) k =>
    z.compContinuousLinearMap (fderiv ℝ f x)) ((D).compatible w (a b) (hz b))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
