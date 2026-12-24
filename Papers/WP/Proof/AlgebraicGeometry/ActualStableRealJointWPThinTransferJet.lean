import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferFinite

/-! A pair of pointwise isomorphic smooth families has equal pulled forms. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

variable {g n d k : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {i j : Index Y}
local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R


variable {f h : RealModel d → RealModel d} {x : RealModel d}

local notation "X" i:max x:max => P.curve i (complexify d x)

theorem realizes_jet (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (hi : f x ∈ (D).chart i) (hj : h x ∈ (D).chart j)
    (he : ∀ᶠ z in 𝓝 x, Nonempty (P.curve i ((c) (f z)) ⟶ P.curve j ((c) (h z)))) :
    ∃ a : Arrow R, a.i = i ∧ a.j = j ∧ f x ∈ (D).overlap a ∧
      (D).arrow a (f x) = h x ∧
      fderiv ℝ ((D).arrow a ∘ f) x = fderiv ℝ h x := by
  obtain ⟨K,hc,h₀,hK⟩ := exists_compact_subset (P j).coordinates.isOpen hj
  have hm : ∀ᶠ z in 𝓝 ((c) (h x)), z ∈ K := mem_interior_iff_mem_nhds.mp h₀
  let I := Pieces.Fibre R i j ((c) (f x)) K
  let _ : Finite I := fibre_finite R hi hc hK
  choose a ha hb hz hu using fun b : I => Forget.Fibre.realizes_branch R hi hK b
  have ha' (b : I) : ContDiffAt ℝ ∞ ((D).arrow (a b) ∘ f) x :=
    (((D).smooth (a b)).contDiffAt (((D).overlapOpen _).mem_nhds (hz b))).comp x hf
  have hf' := ((c).continuousAt.comp hf.continuousAt)
  have huv : ∀ᶠ y in 𝓝 ((c) (f x)), ∀ b : I,
      (a b).branch.change y = (Pieces.germ hi hK b).arrow y := eventually_all.mpr hu
  have hv : ∀ᶠ y in 𝓝 x, ∃ b : I, ((D).arrow (a b) ∘ f) y = h y := by
    filter_upwards [he,hf'.eventually ((P i).coordinates.isOpen.eventually_mem hi),
      ((c).continuousAt.comp hh.continuousAt).eventually hm,
      hf'.eventually (branches_cover R hi hc hK),hf'.eventually huv] with t ht ht' ht'' ht''' hv
    obtain ⟨w,hw,_⟩ := realizes_iso R ht' (hK ht'') ht.some
    obtain ⟨b,he'⟩ := ht''' ((c) (h t),w) ⟨ht'',hw.1,hw.2.1⟩
    refine ⟨b,?_⟩
    change (c).symm ((a b).branch.change ((c) (f t))) = h t
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (hv b).trans (congrArg Prod.fst he').symm
  obtain ⟨b,hb',hm'⟩ := pick (fun b => (D).arrow (a b) ∘ f) h x ha' hh hv
  exact ⟨a b,ha b,hb b,hz b,hb',hm'⟩

theorem transfer (w : (D).forms k)
    (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (hi : f x ∈ (D).chart i) (hj : h x ∈ (D).chart j)
    (he : ∀ᶠ z in 𝓝 x, Nonempty (P.curve i ((c) (f z)) ⟶ P.curve j ((c) (h z)))) :
    (w.val i (f x)).compContinuousLinearMap (fderiv ℝ f x) =
    (w.val j (h x)).compContinuousLinearMap (fderiv ℝ h x) := by
  obtain ⟨a,rfl,rfl,hz,h₁,h₂⟩ := realizes_jet R hf hh hi hj he
  have hu := ((D).smooth a).contDiffAt (((D).overlapOpen _).mem_nhds hz)
  rw [← h₂,fderiv_comp x (hu.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    ← h₁]
  exact congrArg (fun z : OpenSmoothChartArrows.ModelForm (V) k =>
    z.compContinuousLinearMap (fderiv ℝ f x))
    ((D).compatible w a hz)

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
