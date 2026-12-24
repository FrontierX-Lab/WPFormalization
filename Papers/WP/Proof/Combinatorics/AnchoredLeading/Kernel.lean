import Papers.WP.Proof.Combinatorics.AnchoredLeading.Bijection
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport
import Papers.WP.Proof.Combinatorics.RootedGenus.Ratio

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.AnchoredLeading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)

/-- Actual anchored original class kernel equals its SAME-G source cut
kernel on the original nonnegative edge orthant, via a TRUE isomorphism. -/
lemma anchored_volume_eq (o : AnchoredOrbits T S a (g:=g) (n:=n))
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (T.cut o.val).volumeProduct G x=(S.cutData a (anchoredCusps T S a o)).volumeProduct G x :=
  (anchoredIsomorphism T S a o).volumeProduct_eq G x hx (T.cut_stable o.val)

/-- Complete actual genus-anchored classes with the ORIGINAL inherited root
cusp histograms fixed. Under the unique positive-genus root the histogram is
independent of realization choices, by the proved rigidity theorem. -/
def rootedClassSet (U : Finset (Fin q)) (d : Fin q → ℕ) : Finset (AnchoredOrbits T S a (g:=g) (n:=n)) :=
  Finset.univ.filter (fun o => ∀ i∈U, cutCuspHistogram (anchoredCusps T S a o) i=d i)

/-- Exact actual ORIGINAL class sum, including every original cusp label
exactly once, equals the literal original rooted WP kernel. There is no
assumed bijection, orbit count, volume formula or decorated MI field. -/
theorem actual_root_class_sum_eq_kernel (hS : S.Connected) (root : Fin q) (m : ℕ)
    (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    (hEuler : (∑ i, a i)+r+1=g+q) (U : Finset (Fin q)) (d : Fin q → ℕ)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈rootedClassSet T S a U d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)=rootCuspKernel P G S U d a n x := by
  let e := stableAssignmentEquiv T S a hS root m hm hroot hz hEuler (n:=n)
  let fraw : (Fin n → Fin q) → ℝ := fun sigma =>
    if (∀ i∈U, cutCuspHistogram sigma i=d i) then (S.cutData a sigma).volumeProduct G x else 0
  let f : stableAssignments S a n → ℝ := fun sigma => fraw sigma.val
  rw [rootedClassSet,Finset.sum_filter]
  calc
    _ = ∑ o : AnchoredOrbits T S a (g:=g) (n:=n), f (e o) := by
      apply Finset.sum_congr rfl
      intro o _
      change (if (∀ i∈U, cutCuspHistogram (anchoredCusps T S a o) i=d i) then (T.cut o.val).volumeProduct G x else 0)=
        (if (∀ i∈U, cutCuspHistogram (anchoredCusps T S a o) i=d i) then
          (S.cutData a (anchoredCusps T S a o)).volumeProduct G x else 0)
      split_ifs
      · exact anchored_volume_eq T S a o x hx
      · rfl
    _ = ∑ sigma : stableAssignments S a n, f sigma := Equiv.sum_comp e f
    _ = ∑ sigma∈stableAssignments S a n, fraw sigma := by
      change (∑ sigma : stableAssignments S a n, fraw sigma.val)=_
      exact Finset.sum_coe_sort (stableAssignments S a n) fraw
    _ = rootCuspKernel P G S U d a n x := by
      rw [stableAssignments,Finset.sum_filter]
      unfold rootCuspKernel
      apply Finset.sum_congr rfl
      intro sigma _
      by_cases hs : ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)
      · by_cases hr : ∀ i∈U, cutCuspHistogram sigma i=d i <;> simp [fraw,hs,hr]
      · simp [hs]

end WP.V5.Stage1.AnchoredLeading
