import Papers.WP.Proof.Spectral.WeilPetersson.OrbitRealize

/-! The coarse orbit is determined by the full cut, including on empty orbit fibres. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.MulticurveTopology

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)

def coarseOrbit {g n r q : ℕ} (ι : Fin q ↪ Fin r) (p : T.Orbit g n r) : T.Orbit g n q :=
  (T.exists_coarse_orbit ι p).choose

theorem coarseOrbit_gluing {g n r q : ℕ} (ι : Fin q ↪ Fin r) (p : T.Orbit g n r) :
    Nonempty ((T.cut p).Gluing ι (T.cut (T.coarseOrbit ι p))) :=
  (T.exists_coarse_orbit ι p).choose_spec

theorem coarseOrbit_unique {g n r q : ℕ} (ι : Fin q ↪ Fin r) (p : T.Orbit g n r)
    (o : T.Orbit g n q) (h : Nonempty ((T.cut p).Gluing ι (T.cut o))) :
    T.coarseOrbit ι p = o := by
  obtain ⟨a⟩ := T.coarseOrbit_gluing ι p
  obtain ⟨b⟩ := h
  exact T.cut_classifies _ _ (a.coarse_isomorphism b)

def restrictionOfGluing
    (glue : ∀ {g n r q : ℕ}, Stable g n → ∀ (ι : Fin q ↪ Fin r)
      (p : T.Orbit g n r) (o : T.Orbit g n q) (X : G.Moduli g n (fun _ => 0))
      (f : Fin r → H.Primitive g n X),
      T.orbitMem p X f → T.orbitMem o X (f ∘ ι) →
        Nonempty ((T.cut p).Gluing ι (T.cut o))) :
    MulticurveRestrictionGeometry G H T where
  restrictOrbit := T.coarseOrbit
  cut_restrict := T.coarseOrbit_gluing
  orbitMem_restrict ι p X f hp := by
    obtain ⟨o,ho,_⟩ := T.orbit_partition X (f ∘ ι)
      ((T.orbit_injective p X f hp).comp ι.injective)
      (fun i => T.orbit_simple p X f hp (ι i))
      (fun i j h => T.orbit_disjoint p X f hp (ι i) (ι j) (ι.injective.ne h))
    rw [T.coarseOrbit_unique ι p o (glue (T.cut_source_stable p) ι p o X f hp ho)]
    exact ho

end WP.External.MulticurveTopology
