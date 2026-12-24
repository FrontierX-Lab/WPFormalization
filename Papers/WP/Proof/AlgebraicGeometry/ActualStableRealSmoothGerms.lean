import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothUnmarked

/-! Compactness of the actual orbit space using only germs of unmarked smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)



variable {d : ℕ} (P : Pieces (families hr) d)
variable {I : Type} (l : Ultrafilter I)
local notation "V" => (Ultra.finite l : Type)
local notation "L" => FieldOf l

/-- A stable model of the sampled curve already supplies a limit in the actual orbit space. -/
theorem orbit_limit_of_model (i : Charts hr) (a : I → Rational (families hr i).ground)
    (h : SepTree.Attach.ModelExists V (cartesianStableFamily (families hr i).family
      (generic l (families hr i).ground a))) :
    ∃ z : P.Orbits, Tendsto (P.ofAffine i ∘ a) (l : Filter I) (𝓝 z) := by
  let _ : ∀ i, Smooth (families hr i).ground :=
    (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.1
  let v := generic l (families hr i).ground a
  obtain ⟨B, ⟨e₀⟩⟩ := h
  obtain ⟨j, s, hs, ⟨e₁⟩⟩ := AtlasAt.valuation_model L (covers hr (Spec.algebraMap ℂ V) B)
  let w := e₀ ≫ (cartesianStableFamilyFunctor (inclusion l)).map e₁ ≫
    ((cartesianStableFamilyComposition s (inclusion l)).app (families hr j).family).hom
  have e : (inclusion l ≫ s) ≫ (families hr j).ground = Spec.algebraMap ℂ L := by
    rw [Category.assoc, hs, inclusion_ground]
  obtain ⟨c,b,hc,hb,hw⟩ :=
    represent_arrow l hr v _ (generic_ground l (families hr i).ground a) e w
  have ha : c =ᶠ[(l : Filter I)] a := by
    apply sample_injective
    rw [hc]
    exact read_write _
  refine ⟨_, (P.ofAffine_limit j (a := b) (s := special l _ s hs)
    (specializes l _ s hs b hb)).congr' ?_⟩
  filter_upwards [ha] with x hx
  change P.ofAffine j (b x) = P.ofAffine i (a x)
  rw [← hx]
  obtain ⟨y, hy⟩ := P.orbit_surjective (P.ofAffine i (c x))
  have h' := (P.ofAffine_eq i (c x) y).mp hy.symm
  exact ((P.ofAffine_eq j (b x) y).mpr ⟨inv (hw x).some ≫ h'.some⟩).trans hy

theorem compact_of_smooth_germs (R : P.Pairs) (h : SmoothApproximation hr)
    (h₀ : 2 ≤ g → ∀ m : Ultrafilter (P.Orbits × ℕ),
      SmoothUnmarked g ↥(Ultra.finite m) (FieldOf m)) : CompactSpace P.Orbits := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun l _ => ?_⟩
  obtain ⟨i, a, ha⟩ := lift_ultrafilter hr P l
  obtain ⟨U, hc, hs, hu⟩ := h i
  choose b hb ht using fun x => hu (a x)
  let m := Ultrafilter.of (Pieces.refineSequence l)
  let w : P.Orbits × ℕ → Rational (families hr i).ground := Function.uncurry b
  obtain ⟨z, hlim⟩ := orbit_limit_of_model hr P m i w
    (smooth_sample hr m i w U (fun x => hb x.1 x.2) hs (fun hg => h₀ hg m))
  have H := Pieces.limit_of_approximation R l (P.ofAffine i ∘ a) (P.ofAffine i ∘ w)
    (fun x => P.ofAffine_limit i (a := b x) (s := a x) (ht x)) _ hlim
  refine ⟨z, Set.mem_univ _, ?_⟩
  simpa only [Tendsto, map_id] using H.congr' ha

end WP.AlgebraicGeometry.MarkedCurves.StableReal
