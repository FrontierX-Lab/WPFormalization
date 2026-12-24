import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSupportedComparisons

/-! Smoothness of the sum over every sheet of the comparison complex
points, with a cutoff compactly supported in the target chart. -/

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

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

private theorem separate_functions {A : Type} (u v : Model d → A) (e : A → ℂ)
    (hu : ContinuousAt (e ∘ u) x) (hv : ContinuousAt (e ∘ v) x)
    (h : e (u x) ≠ e (v x)) : ∀ᶠ z in 𝓝 x, u z ≠ v z := by
  filter_upwards [(hu.sub hv).eventually_ne (sub_ne_zero.mpr h)] with z hz
  exact fun he => hz (sub_eq_zero.mpr (congrArg e he))

theorem branch_injective (R : P.Pairs) (hx : x ∈ (P i).coordinates.domain) (hc : IsCompact K)
    (hK : K ⊆ (P j).coordinates.domain) :
    ∀ᶠ z in 𝓝 x, Function.Injective (fun a : Fibre R i j x K => branch hx hK a z) := by
  let _ := fibre_finite R hx hc hK
  let _ := (R i j).affine
  suffices h : ∀ᶠ z in 𝓝 x, ∀ a b : Fibre R i j x K,
      branch hx hK a z = branch hx hK b z → a = b from h.mono fun _ H a b e => H a b e
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  have he : complexPointEval a.val.2 ≠ complexPointEval b.val.2 := by
    intro e
    have hw := eval_injective e
    apply h
    apply Subtype.ext
    refine Prod.ext ((P j).coordinates.injOn (hK a.property.1) (hK b.property.1) ?_) hw
    rw [← a.property.2.2, ← b.property.2.2, hw]
  have hn : ∃ r, complexPointEval a.val.2 r ≠ complexPointEval b.val.2 r := by
    by_contra! hne
    exact he (RingHom.ext hne)
  obtain ⟨r, hr⟩ := hn
  have ht (a : Fibre R i j x K) :
      ContinuousAt (fun z => complexPointEval (branch hx hK a z).2 r) x :=
    ((show RegularNear _ x from (germ hx hK a).lift.analytic).self_of_nhds r).continuousAt
  have hs := separate_functions (x := x) (branch hx hK a) (branch hx hK b)
    (fun t => complexPointEval t.2 r) (ht a) (ht b) (by rwa [branch_center, branch_center])
  exact hs.mono fun _ hz e => False.elim (hz e)

def trace (R : P.Pairs) (i j : Index Y) (K : Set (Model d))
    (t : Values R i j → ℝ) (z : Model d) : ℝ :=
  ∑ᶠ a : Fibre R i j z K, t a.val

theorem trace_local (hx : x ∈ (P i).coordinates.domain) (hc : IsCompact K)
    (hK : K ⊆ (P j).coordinates.domain) (t : Values R i j → ℝ)
    (ht : ∀ a, t a ≠ 0 → a.1 ∈ K) :
    ∀ᶠ z in 𝓝 x, trace R i j K t z =
      ∑ᶠ a : Fibre R i j x K, t (branch hx hK a z) := by
  classical
  let _ := fibre_finite R hx hc hK
  have he : ∀ᶠ z in 𝓝 x, ∀ a : Fibre R i j x K,
      t (branch hx hK a z) ≠ 0 → branch hx hK a z ∈ Fibre R i j z K := by
    apply eventually_all.mpr
    intro a
    filter_upwards [(germ hx hK a).lift.projects, (germ hx hK a).side] with z hz hz'
    exact fun h => ⟨ht _ h, hz, hz'.2.2⟩
  filter_upwards [branches_cover R hx hc hK, branch_injective R hx hc hK, he,
    (P i).coordinates.isOpen.mem_nhds hx] with z hcov hinj hz hz'
  let _ := fibre_finite R hz' hc hK
  let _ := Fintype.ofFinite (Fibre R i j z K)
  let _ := Fintype.ofFinite (Fibre R i j x K)
  rw [trace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ h => ⟨_, hz a h⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
  · intro a _ _ b _ _ h
    exact hinj (congrArg Subtype.val h)
  · intro a _ h
    obtain ⟨b, hb⟩ := hcov a.val a.property
    exact ⟨b, Finset.mem_univ _, by rwa [← hb], Subtype.ext hb.symm⟩

theorem trace_smooth (hx : x ∈ (P i).coordinates.domain) (hc : IsCompact K)
    (hK : K ⊆ (P j).coordinates.domain) (t : Values R i j → ℝ)
    (ht : ∀ a, t a ≠ 0 → a.1 ∈ K)
    (hs : ∀ a : Fibre R i j x K, ContDiffAt ℝ ∞ (fun z => t (branch hx hK a z)) x) :
    ContDiffAt ℝ ∞ (trace R i j K t) x := by
  let _ := fibre_finite R hx hc hK
  let _ := Fintype.ofFinite (Fibre R i j x K)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (trace_local hx hc hK t ht)
  simp only [finsum_eq_sum_of_fintype]
  exact ContDiffAt.sum (fun a _ => hs a)

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
