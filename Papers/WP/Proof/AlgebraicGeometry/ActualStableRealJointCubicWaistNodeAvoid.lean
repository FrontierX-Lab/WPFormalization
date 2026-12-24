import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistNodeGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSeparatedPair

/-! Separate the marked chart from every other section, even over nodal fibres. -/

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

variable {H : Model d × ℂ → Point (P.family j).family.prestable.curve}
    {c : Point (P.family j).family.prestable.curve → Model d × ℂ}

theorem System.marked_separate (hx : x ∈ (P j).coordinates.domain)
    (hc : System.FamilyGerm (P := P) (j := j) H c (x, 0)) {t : Fin n}
    (ht : H (x, 0) = (C).point x ≫ (mark) t) :
    ∀ᶠ q in 𝓝 (x,(0 : ℂ)), ∀ b, b ≠ t → H q ≠ (C).point q.1 ≫ (mark) b := by
  obtain ⟨_,_,U,hU,u,hu,A,p,_,ha,_,hp⟩ := hc
  let _ := (P j).affine
  let _ := (Y₀).family.prestable.proper
  apply eventually_all.mpr
  intro b
  by_cases hb : b = t
  · exact Eventually.of_forall fun _ h => (h hb).elim
  suffices hh : ∀ᶠ q in 𝓝 (x,(0 : ℂ)), H q ≠ (C).point q.1 ≫ (mark) b from
    hh.mono fun _ h _ => h
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  have hv : PointLimit (fun q : Model d × ℂ => (C).point q.1) (l : Filter _) ((C).point x) :=
    fun r => (((C).analytic x hx).self_of_nhds r).continuousAt.tendsto.comp
      ((continuous_fst.tendsto (x,(0 : ℂ))).mono_left hl)
  have hw : PointLimit (fun q => A.point (p q)) (l : Filter _) (A.point (p (x,0))) :=
    fun r => ((A.analytic _ hp.self_of_nhds.1).self_of_nhds r).continuousAt.tendsto.comp
      (ha.continuousAt.tendsto.mono_left hl)
  have he := separated_pair_limit (pr) u ((mark) b) hw hv
    (((hp.filter_mono hl).and hh).mono fun _ h => h.1.2.trans (not_not.mp h.2))
  rw [hp.self_of_nhds.2,ht] at he
  let o := IsLocalRing.closedPoint ℂ
  exact Set.disjoint_left.mp ((Y₀).family.prestable.disjoint hb)
    (Set.mem_range_self (((C).point x) o))
    ⟨(C).point x o,congrArg (fun a => a o) he⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
