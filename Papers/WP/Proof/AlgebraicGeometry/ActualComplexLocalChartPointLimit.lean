import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointOpenLift

/-! An étale coordinate chart contains a complex neighborhood of each
of its values, for the topology of regular-function convergence. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology
open TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {I : Type} {S T W B : Scheme.{0}}

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {d : ℕ} {p : S ⟶ ground} {l : Filter I}

theorem PointLimit.coord {a : I → Point (Space d)} {x : Point (Space d)}
    (h : PointLimit a l x) :
    Tendsto (fun i => ComplexEtale.coord (a i)) l (𝓝 (ComplexEtale.coord x)) := by
  have e (w : Point (Space d)) (j : Fin d) :
      ComplexEtale.coord w j =
        complexPointEval w ((Scheme.ΓSpecIso (Poly d)).inv.hom (MvPolynomial.X j)) := by
    have he := Scheme.ΓSpecIso_inv_naturality (Spec.preimage w)
    rw [Spec.map_preimage] at he
    have he' : (Scheme.ΓSpecIso (Poly d)).inv ≫
        w.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage w := by
      rw [← Category.assoc, ← he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom he' (MvPolynomial.X j)).symm
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [e]
  exact h _

theorem LocalChart.recovers_limit [IsAffine S] (C : LocalChart p d)
    {x : Model d} (hx : x ∈ C.domain) {a : I → Point S}
    (h : PointLimit a l (C.point x)) (hg : ∀ᶠ z in l, a z ≫ p = 𝟙 _) :
    Tendsto (fun z => C.read (a z)) l (𝓝 x) ∧
      ∀ᶠ z in l, C.read (a z) ∈ C.domain ∧ a z = C.point (C.read (a z)) := by
  have ht := (h.comp C.projection).coord
  rw [C.section_eq x hx, coord_param] at ht
  let _ := C.etale
  obtain ⟨b, hb⟩ := affine_lift C.projection (param_analytic x) (C.section_eq x hx)
  have he : ∀ᶠ z in 𝓝 x, C.point z = b z := by
    apply hb.unique (p := id) (c := C.point) tendsto_id
    · intro r
      exact ((show RegularNear _ x from C.analytic x hx).self_of_nhds r).continuousAt
    · filter_upwards [C.isOpen.mem_nhds hx] with z hz
      exact C.section_eq z hz
  have ha : ∀ᶠ z in l, a z = b (C.read (a z)) := by
    apply hb.unique (c := a) ht h
    filter_upwards [hg] with z hz
    exact (param_coord (w := a z ≫ C.projection) (by
      rw [Category.assoc, C.base, hz])).symm
  refine ⟨ht, ?_⟩
  filter_upwards [ht.eventually (C.isOpen.eventually_mem hx), ht.eventually he, ha]
    with z hz he' ha'
  exact ⟨hz, ha'.trans he'.symm⟩

abbrev Rational (p : S ⟶ ground) := {s : Point S // s ≫ p = 𝟙 _}

theorem affine_countable_subcover [IsAffine S] (p : S ⟶ ground) [LocallyOfFiniteType p]
    {J : Type} (U : J → Set (Rational p))
    (h : ∀ s : Rational p, ∃ j, ∀ {I : Type} {l : Filter I} {a : I → Rational p},
      PointLimit (fun z => (a z).val) l s.val → ∀ᶠ z in l, a z ∈ U j) :
    ∃ r : Set J, r.Countable ∧ ∀ x, ∃ i ∈ r, x ∈ U i := by
  classical
  obtain ⟨t, ht⟩ := exists_gens p
  let v (s : Rational p) (a : ↥t) := complexPointEval s.val a.val
  let _ := TopologicalSpace.induced v inferInstance
  let _ := TopologicalSpace.secondCountableTopology_induced _ _ v
  have hv : Topology.IsInducing v := ⟨rfl⟩
  have hc (s : Rational p) : PointLimit (fun z : Rational p => z.val) (𝓝 s) s.val := by
    intro r
    have hr : r ∈ Subring.closure (Set.range (complexGroundScalar p) ∪
        (t : Set Γ(S, ⊤))) := ht.symm ▸ Subring.mem_top r
    induction hr using Subring.closure_induction with
    | mem r h =>
      rcases h with ⟨c, rfl⟩ | h
      · have e (x : Rational p) : complexPointEval x.val (complexGroundScalar p c) = c :=
          complexPointEval_scalar x.property c
        simp only [e]
        exact tendsto_const_nhds
      · exact tendsto_pi_nhds.mp (hv.continuous.tendsto s) ⟨r, h⟩
    | zero => simp
    | one => simp
    | add a b _ _ ha hb => simpa using ha.add hb
    | neg a _ ha => simpa using ha.neg
    | mul a b _ _ ha hb => simpa using ha.mul hb
  have hu : Set.univ ⊆ ⋃ j, interior (U j) := by
    intro s _
    obtain ⟨j, hj⟩ := h s
    exact Set.mem_iUnion.mpr ⟨j, mem_interior_iff_mem_nhds.mpr (hj (a := id) (hc s))⟩
  obtain ⟨r, hr, he⟩ := isLindelof_univ.elim_countable_subcover _ (fun _ => isOpen_interior) hu
  refine ⟨r, hr, ?_⟩
  intro s
  obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp (he (Set.mem_univ s))
  exact ⟨j, hj, interior_subset hmem⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
