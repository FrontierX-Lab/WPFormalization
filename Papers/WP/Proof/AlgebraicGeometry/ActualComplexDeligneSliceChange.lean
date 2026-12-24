import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilySlice

/-! Transfer between a nearby disk and the disk of its own centre. -/

noncomputable section
set_option autoImplicit false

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

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

variable {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "K" i => Patch.recover (S.patch i) R hx he hY hZ

def RegularSlice (y : Model d) : Prop :=
  ∀ i z, z ∈ closedBall (0 : ℂ) (S.disk i).r →
    FamilyGerm (P := P) (j := j) (H i) (K i) (y, z)

theorem regular_slices : ∀ᶠ y in 𝓝 x, S.RegularSlice R hx he hY hZ y :=
  S.family_germs R hx he hY hZ

theorem regular_centre : S.RegularSlice R hx he hY hZ x :=
  (S.regular_slices R hx he hY hZ).self_of_nhds

namespace RegularSlice

variable {S R hx he hY hZ} {y : Model d} (h : S.RegularSlice R hx he hY hZ y)

def disk (i : Fin S.size) : FamilySlice P j y where
  «H» := (H i)
  inv := (K i)
  radius := (S.disk i).small.r
  germ z hz := h i z
    (ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hz))

variable (hy : y ∈ (P j).coordinates.domain)
    [Smooth (P.curve j y).prestable.projection] (T : System F (P.curve j y))
    (i : Fin S.size) (r : Fin T.size)

local notation "D" => RegularSlice.disk h i
local notation "E" => RegularSlice.disk (regular_centre T R hy he hY hZ) r
local notation "pt" t => Disk.point (System.disk T r) t ≫
  pullback.fst pr (LocalChart.point (FramedChart.coordinates (P j)) y)

def sliceChange : OpenPartialHomeomorph ℂ ℂ := (D).change (E)

local notation "δ" => sliceChange h hy T i r

theorem centre_point {t : ℂ} (ht : t ∈ ball (0 : ℂ) (T.disk r).small.r) :
    (E).point t = (pt t) :=
  (T.patch r).family_at R hy he hY hZ
    (ball_subset_closedBall (ball_subset_ball (T.disk r).small_lt.le ht))

theorem source {z : ℂ} :
    z ∈ (δ).source ↔ z ∈ ball (0 : ℂ) (S.disk i).small.r ∧
      ∃ t ∈ ball (0 : ℂ) (T.disk r).small.r, (H i) (y, z) = (pt t) := by
  constructor
  · rintro ⟨hz,t,ht,heq⟩
    exact ⟨hz,t,ht,heq.trans (centre_point (R := R) (he := he) (hY := hY)
      (hZ := hZ) hy T r ht)⟩
  rintro ⟨hz,t,ht,heq⟩
  exact ⟨hz,t,ht,heq.trans (centre_point (R := R) (he := he) (hY := hY)
    (hZ := hZ) hy T r ht).symm⟩

theorem target {t : ℂ} :
    t ∈ (δ).target ↔ t ∈ ball (0 : ℂ) (T.disk r).small.r ∧
      ∃ z ∈ ball (0 : ℂ) (S.disk i).small.r, (H i) (y, z) = (pt t) := by
  constructor
  · rintro ⟨ht,z,hz,heq⟩
    exact ⟨ht,z,hz,heq.symm.trans (centre_point (R := R) (he := he) (hY := hY)
      (hZ := hZ) hy T r ht)⟩
  rintro ⟨ht,z,hz,heq⟩
  exact ⟨ht,z,hz,(heq.trans (centre_point (R := R) (he := he) (hY := hY)
    (hZ := hZ) hy T r ht).symm).symm⟩

theorem transfer_eq {z t : ℂ} (ht : t ∈ ball (0 : ℂ) (T.disk r).small.r)
    (heq : (H i) (y, z) = (pt t)) : (δ) z = t :=
  (D).transfer_eq (E) ht (heq.trans (centre_point (R := R) (he := he) (hY := hY)
    (hZ := hZ) hy T r ht).symm)

theorem transfer {z : ℂ} (hz : z ∈ (δ).source) :
    (δ) z ∈ ball (0 : ℂ) (T.disk r).small.r ∧ (H i) (y, z) = (pt ((δ) z)) := by
  obtain ⟨ht,heq⟩ := (D).moves (E) hz
  exact ⟨ht,heq.trans (centre_point (R := R) (he := he) (hY := hY)
    (hZ := hZ) hy T r ht)⟩

theorem analytic {z : ℂ} (hz : z ∈ (δ).source) : AnalyticAt ℂ (δ) z :=
  ((D).holomorphic (E) hz).1

theorem jacobian {z : ℂ} (hz : z ∈ (δ).source) : (fderiv ℝ (δ) z).det ≠ 0 :=
  (D).jacobian (E) hz

theorem transfer_near {z : ℂ} (hz : z ∈ (δ).source) :
    ∀ᶠ w in 𝓝 z, (H i) (y, w) = (pt ((δ) w)) := by
  filter_upwards [(δ).open_source.eventually_mem hz] with w hw
  exact (h.transfer hy T i r hw).2

end RegularSlice

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
