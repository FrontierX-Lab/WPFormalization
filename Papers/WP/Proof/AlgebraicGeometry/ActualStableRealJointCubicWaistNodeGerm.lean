import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistNodePair
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyGerm

/-! A family chart along a marked section, with no smoothness assumption on the full fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Tail SepTree.Cutting
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {j : Index Y} {x : Model d}

local notation "Y₀" => Pieces.family P j
local notation "X" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y₀)))
local notation "C" => FramedChart.coordinates (P j)

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

theorem System.marked_germs (hx : x ∈ (P j).coordinates.domain) (t : Fin n) :
    ∃ (H : Model d × ℂ → Point X) (c : Point X → Model d × ℂ),
      H (x, 0) = (C).point x ≫ (mark) t ∧
      ∀ᶠ q in 𝓝 (x, (0 : ℂ)), System.FamilyGerm (P := P) (j := j) H c q := by
  obtain ⟨U,hU,u,hu,A,z,hz,he⟩ := Patch.marked_total_chart hx t
  obtain ⟨p,hp,hz',ha,hb,hg⟩ := Patch.marked_pair u A hx t hz he
  let _ : Nonempty (Point U) := ⟨A.point z⟩
  let l := fun v : Point U => v ≫ u
  have hi : Function.Injective l := fun _ _ h => (cancel_mono u).mp h
  let H := fun q => A.point (p.symm q) ≫ u
  let c := fun a => p (A.read (Function.invFun l a))
  have hs : p.symm (x,0) = z := by rw [← hp,p.left_inv hz']
  have ht := hb.continuousAt.tendsto
  rw [hs] at ht
  have hm : (x, (0 : ℂ)) ∈ p.target := hp ▸ p.map_source hz'
  have hq := (p.open_target.eventually_mem hm).and (ht.eventually hg)
  have hh : ∀ᶠ q in 𝓝 (x, (0 : ℂ)),
      q.1 ∈ (C).domain ∧ H q ≫ pr = (C).point q.1 := by
    filter_upwards [hq] with q h
    have e := h.2
    rw [p.right_inv h.1] at e
    exact e.2
  have hr : c ∘ H =ᶠ[𝓝 (x, (0 : ℂ))] id := by
    filter_upwards [hq] with q h
    change p (A.read (Function.invFun l (l (A.point (p.symm q))))) = q
    rw [Function.leftInverse_invFun hi,A.read_point h.2.1,p.right_inv h.1]
  refine ⟨H,c,?_,?_⟩
  · dsimp only [H]
    rw [hs,he]
  filter_upwards [hh.eventually_nhds,hr.eventuallyEq_nhds,hq.eventually_nhds,
    hb.eventually_analyticAt,ht.eventually ha.eventually_analyticAt] with q h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁,h₂,U,hU,u,hu,A,p.symm,h₃.self_of_nhds.1,h₄,h₅,?_⟩
  exact h₃.mono fun _ h => ⟨h.2.1,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
