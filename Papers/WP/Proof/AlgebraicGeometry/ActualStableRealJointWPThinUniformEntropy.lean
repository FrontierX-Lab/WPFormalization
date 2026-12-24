import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEntropyChart

/-! Uniform entropy estimate over every stable marked topological type. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion

open StableMarkedFamilyOver Brody
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "P" => domains hr
local notation "Q" => source hr
local notation "I₀" => Index (families hr)
local notation "I₁" => Index (families (stable_succ hr))
local notation "U₀" => Model (WP.dimension g n)
local notation "U₁" => Model (WP.dimension g (n + 1))
local notation "F" => forget hr
variable (j : Index (families hr))
local notation "G" => StableMarkedFamilyOver.family ((domains hr).family j)
local notation "s₀" => (P j).coordinates.point
local notation "π₀" => (G).prestable.projection
local notation "O₁" => (source hr).Orbits

theorem lower_window {x : U₀} (hx : x ∈ (P j).coordinates.domain)
    {W : Set (U₀)} (hu : W ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 ((P).orbit ⟨j,x,hx⟩), ∃ w ∈ W, ∃ hw : w ∈ (P j).coordinates.domain,
      (P).orbit ⟨j,w,hw⟩ = v := by
  obtain ⟨u,h,hs,he⟩ := cutoff_at (P) j x
    (inter_mem hu ((P j).coordinates.isOpen.mem_nhds hx)) Set.inter_subset_right
  have hp : 0 < u.weight x := he.symm ▸ one_pos
  have ha : (P).orbit ⟨j,x,hx⟩ ∈ u.saturation := by
    refine (u.mem_saturation _).mpr (u.active_iff.mpr ⟨x,u.supported _ hp.ne',hp,?_⟩)
    rw [h]
    exact ⟨𝟙 _⟩
  filter_upwards [(u.open_saturation (comparisons hr)).eventually_mem ha] with v hv
  obtain ⟨⟨l,t,ht⟩,rfl,hact⟩ := hv
  obtain ⟨w,hw,_,a⟩ := u.active_iff.mp hact
  have hw' := hs hw
  refine ⟨w,hw'.1,hw'.2,Eq.symm (((P).orbit_eq ⟨l,t,ht⟩ ⟨j,w,hw'.2⟩).mpr ?_)⟩
  change Nonempty ((P).curve l t ⟶ (P).curve u.target w) at a
  rwa [h] at a

theorem represented (C : StableMarkedCurveFamily k₀ g n) [Smooth C.prestable.projection] :
    ∃ (i : I₀) (x : U₀), x ∈ (P i).coordinates.domain ∧ Nonempty (C ⟶ (P).curve i x) := by
  let _ := Surface.connected hr C
  obtain ⟨a⟩ := (inferInstance : Nonempty (Surface hr C))
  let D := (centered_patch C a).choose
  have h := (F).mapsChart D.i (D.lands 0)
  rw [D.projects 0 (mem_closedBall_self D.disk.pos.le)] at h
  exact ⟨(F).onIndex D.i,D.x,h,⟨Groupoid.inv D.u⟩⟩

theorem entropy_uniform (hμ : FlatAtSites hr (specialSites hr) μ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (C : StableMarkedCurveFamily k₀ g n)
      [Smooth C.prestable.projection] (S : Forget.Fibre.System (forget hr) C),
      (∀ k, Integrable (entropy μ U C S k)) ∧
      (∑ k, ∫ z, entropy μ U C S k z) ≤ b := by
  classical
  let _ := actual_compact hr
  let L := fun b : ℝ => {v : (P).Orbits | ∀ (i : I₀) (x : U₀) (hx : x ∈ (P i).coordinates.domain),
    (P).orbit ⟨i, x, hx⟩ = v →
    ∀ (C : StableMarkedCurveFamily k₀ g n) [Smooth C.prestable.projection],
      (C ⟶ (P).curve i x) → Estimate μ U C b}
  have hc : Set.univ ⊆ ⋃ b, interior (L b) := by
    intro v _
    obtain ⟨⟨i,x,hx⟩,rfl⟩ := (P).orbit_surjective v
    obtain ⟨b,hb⟩ := entropy_chart μ U i hμ hx
    refine Set.mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply (lower_window i hx (W := {y |
      ∀ (C : StableMarkedCurveFamily k₀ g n) [Smooth C.prestable.projection],
      (C ⟶ (P).curve i y) → Estimate μ U C b}) hb).mono
    rintro v ⟨y,hy,hy',he⟩ l z hz he' C _ e
    obtain ⟨a⟩ := ((P).orbit_eq ⟨l,z,hz⟩ ⟨i,y,hy'⟩).mp (he'.trans he.symm)
    exact hy C (e ≫ a)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨∑ b ∈ t, |b|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro C _ S
  obtain ⟨i,x,hx,h⟩ := represented (hr := hr) C
  obtain ⟨e⟩ := h
  obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ((P).orbit ⟨i,x,hx⟩)))
  have he : |b| ≤ ∑ b ∈ t, |b| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hb
  obtain ⟨h₁,h₂⟩ := interior_subset hb' i x hx rfl C e S
  exact ⟨h₁,h₂.trans ((le_abs_self b).trans he)⟩

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
