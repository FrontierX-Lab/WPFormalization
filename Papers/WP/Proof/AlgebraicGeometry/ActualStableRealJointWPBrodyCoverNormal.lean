import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyRetainDisk

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g (n + 1))
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks

open Clutch.Contract Forget Forget.Fibre
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable [IsAffine Y] [IsLocallyNoetherian Y] (q : Y ⟶ k₀) [LocallyOfFiniteType q]
    {u : I → Point Y} {v : Point Y} {D : I → ℂ → Point C.prestable.curve}
local notation "p₀" => (π₀) ≫ q
local notation "K₀" => closedBall (0 : ℂ) 1


set_option maxHeartbeats 800000 in
-- The source family and both pullbacks retain their original structural projections.
theorem cover_normal (hr : 2 < 2 * g + n) (hk : Keeps C.prestable (v (o)))
    (hg : v ≫ q = 𝟙 _) (hv : PointLimit u L v)
    (hd : ∀ᶠ i in L, u i ≫ q = 𝟙 _ ∧ CoverDisk C (u i) (D i)) :
    Converges (fun t : I × ℂ => D t.1 t.2) (L ×ˢ 𝓝 0) (v ≫ (σ₀) 0) := by
  classical
  obtain ⟨S,hS,j,hj,w,hw,hs⟩ := after_open C q hr hk
  let _ : IsLocallyNoetherian S := isLocallyNoetherian_of_isOpenImmersion j
  let _ : IsClosedImmersion w := isClosedImmersion_of_comp_eq_id (j ≫ q) w
    (by rw [← Category.assoc,hw,hg])
  obtain ⟨y,hy,hy'⟩ := hv.open_lift j hw
  let E := after C j hs
  let l := pullback.fst (π₀) j
  let m := (cartesianStableFamily C j).prestable.marks 0
  have hm : m ≫ l = j ≫ (σ₀) 0 :=
    cartesianMarks_fst (π₀) j (σ₀) C.prestable.section_eq 0
  have _ : Nonempty (Point E.prestable.curve) := ⟨w ≫ m⟩
  let H (i : I) (b : ℂ → Point E.prestable.curve) := ∀ z ∈ ball (0 : ℂ) 2,
    b z ≫ l = D i z ∧ b z ≫ E.prestable.projection = y i ∧ Plot b z ∧ Ordinary E (b z)
  let b (i : I) := Classical.epsilon (H i)
  have hh : ∀ᶠ i in L, H i (b i) := by
    filter_upwards [hd,hy'] with i hi hi'
    apply Classical.epsilon_spec
    exact CoverDisk.lift C j hs (y := y i) (B := D i) (by rw [hi']; exact hi.2)
  have hb : Converges (fun i => b i 0) L (w ≫ m) := by
    refine ⟨S,hS,m,y,w,hy,rfl,?_⟩
    filter_upwards [hh,hd,hy'] with i hi hi' hi''
    apply (cancel_mono l).mp
    rw [Category.assoc,hm,← Category.assoc,hi'',(hi 0 (mem_ball_self (by norm_num))).1,hi'.2.1]
  have he := normal_family E (j ≫ q) hr hy _ hb (by
    filter_upwards [hh,hd,hy'] with i hi hi' hi'' z hz
    obtain ⟨_,ha,hb',hc⟩ := hi z (closedBall_subset_ball (by norm_num) hz)
    exact ⟨hb',by rw [← Category.assoc,ha,← Category.assoc,hi'',hi'.1],ha,hc⟩)
  have he' := joint_centre he
  have hx : (w ≫ m) ≫ l = v ≫ (σ₀) 0 := by rw [Category.assoc,hm,← Category.assoc,hw]
  rw [← hx]
  apply he'.map l
  filter_upwards [hh.prod_mk (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 2))]
    with t ht
  exact (ht.1 _ ht.2).1

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
