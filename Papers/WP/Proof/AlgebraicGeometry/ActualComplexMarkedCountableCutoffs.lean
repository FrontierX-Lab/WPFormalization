import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLocalChartPointLimit

/-! The complex points of a countable atlas of affine finite-type schemes
supply a countable cover by compactly supported cutoffs on the framed
coordinate charts. This gives the locally finite family used in the trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (P)
variable [∀ i, IsAffine (Y i).base]

def neighborhood (i : ι) (u : Cutoff P) : Set (Rational (Y i).ground) :=
  {s | ∃ y ∈ u.support, 1 / 2 < u.weight y ∧
    Nonempty (cartesianStableFamily (Y i).family s.val ⟶ P.curve u.target y)}

theorem neighborhood_at (i : ι) (s : Rational (Y i).ground) :
    ∃ u : Cutoff P, ∀ {I : Type} {l : Filter I} {a : I → Rational (Y i).ground},
      PointLimit (fun z => (a z).val) l s.val → ∀ᶠ z in l, a z ∈ P.neighborhood i u := by
  let b : Index Y := ⟨i, s⟩
  let C := (P b).coordinates
  let _ := (P b).affine
  let _ := (P b).immersion
  obtain ⟨u, hu, _, hw⟩ := cutoff_at P b (P b).x (C.isOpen.mem_nhds (P b).mem) Set.Subset.rfl
  refine ⟨u, ?_⟩
  intro I l a ha
  obtain ⟨w, hw', he⟩ := ha.open_lift (P b).j (P b).center
  have hg : ∀ᶠ z in l, w z ≫ (P b).j ≫ (Y b.1).ground = 𝟙 _ := by
    filter_upwards [he] with z hz
    rw [← Category.assoc, hz]
    exact (a z).property
  obtain ⟨ht, hr⟩ := C.recovers_limit (P b).mem hw' hg
  have hpos : ∀ᶠ z in l, 1 / 2 < u.weight (C.read (w z)) :=
    ((u.smooth.continuous.tendsto _).comp ht).eventually
      (lt_mem_nhds (by rw [hw]; norm_num))
  filter_upwards [he, hr, hpos] with z hz hz' hp
  let y := C.read (w z)
  refine ⟨y, u.supported _ (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hp).ne', hp, ?_⟩
  rw [hu]
  have h : C.point y ≫ (P b).j = (a z).val := by
    rw [show C.point y = w z from hz'.2.symm, hz]
  exact ⟨eqToHom (congrArg (cartesianStableFamily (Y i).family) h.symm) ≫
    ((cartesianStableFamilyComposition (P b).j (C.point y)).app (Y i).family).inv⟩

variable [∀ i, LocallyOfFiniteType (Y i).ground]

theorem countable_cutoffs [Countable ι] :
    ∃ (J : Type) (U : J → Cutoff P), Countable J ∧ ∀ i x,
      x ∈ (P i).coordinates.domain → ∃ a, (U a).meets i x (1 / 2) := by
  choose s hs hc using fun i => affine_countable_subcover (Y i).ground
    (P.neighborhood i) (P.neighborhood_at i)
  let _ (i : ι) : Countable (s i) := (hs i).to_subtype
  let J := Σ i, ↥(s i)
  refine ⟨J, fun a => a.2.val, inferInstance, ?_⟩
  intro i x hx
  let v := (P i).coordinates.point x
  have he : (v ≫ (P i).j) ≫ (Y i.1).ground = 𝟙 _ := by
    rw [Category.assoc]
    exact (P i).coordinates.ground_eq hx
  obtain ⟨u, hu, y, hy, hpos, ⟨e⟩⟩ := hc i.1 ⟨_, he⟩
  exact ⟨⟨i.1, u, hu⟩, y, hy, hpos, ⟨((cartesianStableFamilyComposition
    (P i).j v).app (Y i.1).family).hom ≫ e⟩⟩

theorem exists_cutoffs [Countable ι] (R : P.Pairs) :
    ∃ L : Type, Nonempty (Cutoffs P L) := by
  obtain ⟨J, U, h, hU⟩ := P.countable_cutoffs
  exact refine_countable R U hU

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
