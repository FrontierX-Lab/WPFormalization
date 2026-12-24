import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneRatio

/-! Simultaneous control of two logarithmic readings from one rational frame. -/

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
    {l : Fin (n + 1)} {B : Q.Pairs} (m n' : Hermitian.Metric (line B l))


local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ


open StableReal.Joint.Physical.Liouville
open StableReal.Joint.Physical.Boundary.Variation
open Relative.Density

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

def Twin (i : Index Z) (a b : Model e → ℝ) (y : Model e) : Prop :=
  InFrame m i a y ∧ InFrame n' i b y ∧
    ∀ᶠ w in 𝓝 y, b w = a w + (logMetric n' i w - logMetric m i w)

variable {m n'}

omit R hx he hY hZ [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground] in
theorem Twin.near {i : Index Z} {a b : Model e → ℝ} {y : Model e}
    (h : Twin m n' i a b y) : ∀ᶠ w in 𝓝 y, Twin m n' i a b w := by
  filter_upwards [h.1.near, h.2.1.near, h.2.2.eventually_nhds] with _ h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

omit R hx he hY hZ [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground] in
theorem Twin.quotient {i : Index Z} {a b : Model e → ℂ} {y : Model e}
    (hy : y ∈ (Q i).coordinates.domain) (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y)
    (ha' : a y ≠ 0) (hb' : b y ≠ 0) :
    Twin m n' i (quotientLog m i a b) (quotientLog n' i a b) y := by
  refine ⟨quotientLog_regular m hy ha hb ha' hb', quotientLog_regular n' hy ha hb ha' hb', ?_⟩
  filter_upwards [ha.continuousAt.eventually_ne ha', hb.continuousAt.eventually_ne hb']
    with w hw hh
  simp only [quotientLog, ite_eq_right (not_or.mpr ⟨hw, hh⟩)]
  ring

variable (m n')

def CloseTwin (i : Index Z) (a b : Model e → ℝ) (r : ℝ) (y : Model e) : Prop :=
  Twin m n' i a b y ∧ ‖a y‖ < r ∧ ‖b y‖ < r

omit [∀ i, SmoothOfRelativeDimension d (Y i).ground] in
theorem twin_bound (f g t v : Fin S.size → Model e → ℝ)
    (hp : ∀ i z, z ∈ (K i) →
      Twin m n' (I i) (f i) (t i) ((L i) (x, z)) ∨
      Twin m n' (I i) (g i) (v i) ((L i) (x, z))) :
    ∃ r : ℝ, ∀ i z, z ∈ (K i) →
      CloseTwin m n' (I i) (f i) (t i) r ((L i) (x, z)) ∨
      CloseTwin m n' (I i) (g i) (v i) r ((L i) (x, z)) := by
  have aux (i : Fin S.size) : ∃ r : ℝ, ∀ z ∈ (K i),
      CloseTwin m n' (I i) (f i) (t i) r ((L i) (x, z)) ∨
      CloseTwin m n' (I i) (g i) (v i) r ((L i) (x, z)) := by
    have hk : IsCompact ((fun z => (L i) (x, z)) '' (K i)) := by
      apply (isCompact_closedBall _ _).image_of_continuousOn
      intro z hz
      exact (((S.patch i).sheet_near R hx he hY hZ hz).1.continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    obtain ⟨r, hr⟩ := Relative.bounded_choice hk
      (A := Twin m n' (I i) (f i) (t i)) (B := Twin m n' (I i) (g i) (v i))
      (f := fun y => max ‖f i y‖ ‖t i y‖) (g := fun y => max ‖g i y‖ ‖v i y‖) (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hp i z hz).imp
          (fun a => ⟨a, a.1.smooth.continuousAt.norm.max a.2.1.smooth.continuousAt.norm⟩)
          (fun a => ⟨a, a.1.smooth.continuousAt.norm.max a.2.1.smooth.continuousAt.norm⟩))
      (fun _ h => h.near) (fun _ h => h.near)
    refine ⟨r, fun z hz => ?_⟩
    exact (hr _ ⟨z, hz, rfl⟩).imp
      (fun a => ⟨a.1, max_lt_iff.mp ((Real.le_norm_self _).trans_lt a.2)⟩)
      (fun a => ⟨a.1, max_lt_iff.mp ((Real.le_norm_self _).trans_lt a.2)⟩)
  choose r hr using aux
  obtain ⟨b, hb⟩ := (Set.finite_range r).bddAbove
  refine ⟨b, fun i z hz => ?_⟩
  have hi : r i ≤ b := hb (Set.mem_range_self i)
  exact (hr i z hz).imp
    (fun a => ⟨a.1, a.2.1.trans_le hi, a.2.2.trans_le hi⟩)
    (fun a => ⟨a.1, a.2.1.trans_le hi, a.2.2.trans_le hi⟩)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
