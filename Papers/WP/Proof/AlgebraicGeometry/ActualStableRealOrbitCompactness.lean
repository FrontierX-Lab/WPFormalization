import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFiniteAtlas

/-! Compactness follows from affine point limits up to marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter
variable {d : ℕ} (P : Pieces (families hr) d)

theorem lift_ultrafilter (l : Ultrafilter P.Orbits) :
    ∃ (i : Charts hr) (a : P.Orbits → Rational (families hr i).ground),
      (P.ofAffine i ∘ a) =ᶠ[(l : Filter P.Orbits)] id := by
  classical
  obtain ⟨J,b,hJ,hb⟩ := finite_orbit_cover hr P
  obtain ⟨j,hj⟩ := frequently_exists.mp ((Eventually.of_forall
    (f := (l : Filter P.Orbits)) hb).frequently)
  have h := Ultrafilter.frequently_iff_eventually.mp hj
  obtain ⟨x₀,s₀,_⟩ := h.exists
  refine ⟨b j, fun x => if hx : ∃ s, P.ofAffine (b j) s = x then hx.choose else s₀, ?_⟩
  filter_upwards [h] with x hx
  simpa only [Function.comp_apply, dite_eq_left hx, id_eq] using hx.choose_spec

theorem compact_of_change
    (h : ∀ (l : Ultrafilter P.Orbits) (i : Charts hr)
        (a : P.Orbits → Rational (families hr i).ground),
      ∃ (j : Charts hr) (b : P.Orbits → Rational (families hr j).ground)
        (s : Rational (families hr j).ground),
        PointLimit (fun x => (b x).val) (l : Filter P.Orbits) s.val ∧
        (P.ofAffine j ∘ b) =ᶠ[(l : Filter P.Orbits)] (P.ofAffine i ∘ a)) :
    CompactSpace P.Orbits := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun l _ => ?_⟩
  obtain ⟨i,a,ha⟩ := lift_ultrafilter hr P l
  obtain ⟨j,b,s,hb,he⟩ := h l i a
  refine ⟨P.ofAffine j s, Set.mem_univ _, ?_⟩
  have t := (P.ofAffine_limit j (a := b) (s := s) hb).congr' (he.trans ha)
  simpa only [Tendsto, map_id] using t


end WP.AlgebraicGeometry.MarkedCurves.StableReal
