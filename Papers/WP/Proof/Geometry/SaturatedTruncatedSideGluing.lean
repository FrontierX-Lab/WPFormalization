import Papers.WP.Proof.Geometry.PrescribedActualDisk

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hc : klein o ∈ interior (affineRegion f))

/-- Actual original whole cyclic contacts, not a projection-kernel catalog. -/
def trueCyclicSeamLabels :=
  {s : Fin (affineVertices f).card × Γ // s.2 ≠ 1 ∧
    closedRelativeDeckContact Γ o f s.2 = segment ℝ
      (orderedAffineVertex f (klein o) hc s.1)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card s.1))}

/-- Restrict the original partial inverse matrices to the actual given subset. -/
def cutSideStep (A : Set ℍ) (x y : A) : Prop :=
  ∃ s : trueCyclicSeamLabels Γ o f hc,
    klein x.val ∈ segment ℝ (orderedAffineVertex f (klein o) hc s.val.1)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card s.val.1)) ∧
    y.val = s.val.2⁻¹ • x.val

variable [IsCancelSMul Γ ℍ]

/-- There are at most as many genuine nonunit matrices as original cyclic sides. -/
theorem finite_trueCyclicSeamLabels (hcompact : IsCompact (affineRegion f)) :
    Finite (trueCyclicSeamLabels Γ o f hc) := by
  apply Finite.of_injective (fun s : trueCyclicSeamLabels Γ o f hc => s.val.1)
  rintro ⟨⟨i, a⟩, ha, hca⟩ ⟨⟨j, b⟩, hb, hcb⟩ he
  change i = j at he
  subst j
  apply Subtype.ext
  change (i, a) = (i, b)
  congr 1
  apply nonunit_labels_eq_of_two_zero_endpoints Γ o a b ha hb
    (orderedAffineVertex f (klein o) hc i)
    (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i))
    (orderedAffineVertex_adjacent_ne f hcompact (klein o) hc i)
  · exact (hca.symm ▸ left_mem_segment ℝ _ _).2
  · exact (hca.symm ▸ right_mem_segment ℝ _ _).2
  · exact (hcb.symm ▸ left_mem_segment ℝ _ _).2
  · exact (hcb.symm ▸ right_mem_segment ℝ _ _).2

omit [IsCancelSMul Γ ℍ] in
/-- Each actual restricted generator preserves the original full orbit projection. -/
theorem cutSideStep_projection (A : Set ℍ) {x y : A}
    (h : cutSideStep Γ o f hc A x y) :
    OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val := by
  obtain ⟨s, _, hy⟩ := h
  rw [hy, OrbitSurface.projection_smul]

variable [DiscreteTopology Γ] (C : Set ℍ) (hInv : Invariant Γ C) (hC : IsClosed C)
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f)) (hconv : GeodesicallyConvex C)
variable (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
variable (A : Set ℍ) (hAD : A ⊆ fundamentalDomain Γ C o)
variable (hsat : ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
  OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → x ∈ A → y ∈ A)

include hInv hC hclosure hpoint hsub hcompact hconv ho hgeo hAD hsat in
/-- Every intermediate point in the original generating chain remains in the same
saturated actual subset. No new side generator or desired finite-pair interface is assumed. -/
theorem projection_eq_iff_cutSideEqv (x y : A) :
    OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val ↔
      EqvGen (cutSideStep Γ o f hc A) x y := by
  let R := realCyclicSideStep Γ C o f hc
  have hgen (u v : fundamentalDomain Γ C o) :
      fundamentalProjection Γ C o u = fundamentalProjection Γ C o v ↔ EqvGen R u v :=
    real_projection_iff_cyclic_side_eqvGen Γ C o hInv hC f hc hclosure hpoint hsub
      hcompact hconv ho hgeo u v
  constructor
  · intro hxy
    have hold : EqvGen R ⟨x.val, hAD x.property⟩ ⟨y.val, hAD y.property⟩ :=
      (hgen _ _).mp (Subtype.ext hxy)
    have lift (u v : fundamentalDomain Γ C o) (h : EqvGen R u v) :
        ∀ hu : u.val ∈ A, ∀ hv : v.val ∈ A,
          EqvGen (cutSideStep Γ o f hc A) ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
      induction h with
      | rel u v huv =>
        intro hu hv
        obtain ⟨i, a, ha, hcontact, hside, hvalue⟩ := huv
        exact EqvGen.rel _ _ ⟨⟨⟨i, a⟩, ha, hcontact⟩, hside, hvalue⟩
      | refl => intro hu hv; exact EqvGen.refl _
      | symm u v _ ih => intro hu hv; exact EqvGen.symm _ _ (ih hv hu)
      | trans u v w huv _ ihuv ihvw =>
        intro hu hw
        have hv : v.val ∈ A := hsat u.val u.property v.val v.property
          (congrArg Subtype.val ((hgen u v).mpr huv)) hu
        exact EqvGen.trans _ _ _ (ihuv hu hv) (ihvw hv hw)
    exact lift _ _ hold x.property y.property
  · intro h
    induction h with
    | rel a b hab => exact cutSideStep_projection Γ o f hc A hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihab ihbc => exact ihab.trans ihbc

omit [DiscreteTopology Γ] in
include hAD hsat in
/-- The whole frontier of a closed saturated subregion is itself orbit-saturated
inside the original Dirichlet domain; interior uniqueness excludes boundary/interior mixing. -/
theorem cut_frontier_saturated (hA : IsClosed A) :
    ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
        x ∈ frontier A → y ∈ frontier A := by
  intro x hx y hy hp hxf
  have hxA := hA.frontier_subset hxf
  have hyA := hsat x hx y hy hp hxA
  apply (mem_frontier_iff_notMem_interior hyA).mpr
  intro hyi
  have hyx := interior_dirichlet_projection_fiber Γ o y x
    (interior_mono (fun _ hw => (hAD hw).1) hyi) hx.1 hp.symm
  exact (mem_frontier_iff_notMem_interior hxA).mp hxf (hyx ▸ hyi)

omit [DiscreteTopology Γ] in
include hInv hclosure hpoint hsub hcompact hAD in
/-- A true original seam that meets the actual cut has its genuine inverse whole-side mate. -/
theorem trueSeam_inverse_mate (s : trueCyclicSeamLabels Γ o f hc)
    (hne : (mixedRetainedSide f (klein o) hc A s.val.1).Nonempty) :
    ∃ j : Fin (affineVertices f).card,
      closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
        (orderedAffineVertex f (klein o) hc j)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)) := by
  obtain ⟨x, hx⟩ := hne
  have hxD := hAD hx.2
  have hxC : x ∈ restrictedContact Γ C o s.val.2 := by
    refine ⟨hxD.2, hxD.1, ?_⟩
    apply (dist_eq_iff_kleinDistanceForm_zero o (s.val.2 • o) x).mpr
    exact (s.property.2.symm ▸ hx.1).2
  have himage := kleinAction_image_closedRelativeDeckContact Γ C o f hInv hpoint hsub
    s.val.2 ⟨x, hxC⟩
  let a := orderedAffineVertex f (klein o) hc s.val.1
  let b := orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card s.val.1)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((s.val.2⁻¹ : Γ) : SL(2, ℝ))
  have ha : a ∈ closedRelativeDeckContact Γ o f s.val.2 := by
    rw [s.property.2]; exact left_mem_segment ℝ _ _
  have hb : b ∈ closedRelativeDeckContact Γ o f s.val.2 := by
    rw [s.property.2]; exact right_mem_segment ℝ _ _
  have hn : (closedRelativeDeckContact Γ o f s.val.2⁻¹).Nontrivial := by
    refine ⟨kleinAction g a, ?_, kleinAction g b, ?_, ?_⟩
    · rw [← himage]; exact ⟨a, ha, rfl⟩
    · rw [← himage]; exact ⟨b, hb, rfl⟩
    · intro he
      exact orderedAffineVertex_adjacent_ne f hcompact (klein o) hc s.val.1
        (kleinAction_injOn_closedDisk g (hsub ha.1) (hsub hb.1) he)
  exact nontrivial_relative_contact_is_cyclic_side Γ C o f hcompact hc hclosure
    s.val.2⁻¹ (inv_ne_one.mpr s.property.1) hn

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
include hInv hpoint hAD hsat in
/-- The actual inverse matrix preserves the very same cut on its actual contact side. -/
theorem retained_side_matrix_maps (a : Γ) (i j : Fin (affineVertices f).card)
    (hi : closedRelativeDeckContact Γ o f a = segment ℝ
      (orderedAffineVertex f (klein o) hc i)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)))
    (hj : closedRelativeDeckContact Γ o f a⁻¹ = segment ℝ
      (orderedAffineVertex f (klein o) hc j)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)))
    (x : mixedRetainedSide f (klein o) hc A i) :
    a⁻¹ • x.val ∈ mixedRetainedSide f (klein o) hc A j := by
  have hxD := hAD x.property.2
  have hxC : x.val ∈ restrictedContact Γ C o a := by
    refine ⟨hxD.2, hxD.1, ?_⟩
    exact (dist_eq_iff_kleinDistanceForm_zero o (a • o) x.val).mpr
      ((hi.symm ▸ x.property.1).2)
  have hyC : a⁻¹ • x.val ∈ restrictedContact Γ C o a⁻¹ := by
    rw [← inv_smul_restrictedContact Γ C o hInv a]
    exact ⟨x.val, hxC, rfl⟩
  have hyD : a⁻¹ • x.val ∈ fundamentalDomain Γ C o := ⟨hyC.2.1, hyC.1⟩
  refine ⟨?_, hsat x.val hxD _ hyD (OrbitSurface.projection_smul Γ a⁻¹ x.val).symm
    x.property.2⟩
  rw [← hj]
  exact ⟨(hpoint _).mp hyD,
    (dist_eq_iff_kleinDistanceForm_zero o (a⁻¹ • o) _).mp hyC.2.2⟩

omit [IsCancelSMul Γ ℍ] [DiscreteTopology Γ] hInv hclosure hpoint hsub hcompact hAD hsat in
/-- The same-delta retained arcs have genuine matrix mate reparametrizations.
The parameter is constructed from the actual matrix homeomorphism, never guessed as 1-t. -/
theorem exists_retained_side_mate_reparam
    [hcancel : IsCancelSMul Γ ℍ]
    (hInv' : Invariant Γ C)
    (hclosure' : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (hpoint' : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
    (hsub' : affineRegion f ⊆ closedBall (0 : ℂ) 1)
    (hcompact' : IsCompact (affineRegion f))
    (hAD' : A ⊆ fundamentalDomain Γ C o)
    (hsat' : ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → x ∈ A → y ∈ A)
    (arc : Fin (affineVertices f).card → unitInterval → ℍ)
    (hemb : ∀ i, IsClosedEmbedding (arc i))
    (hrange : ∀ i, range (arc i) = mixedRetainedSide f (klein o) hc A i)
    (s : trueCyclicSeamLabels Γ o f hc) :
    ∃ j : Fin (affineVertices f).card,
      closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
        (orderedAffineVertex f (klein o) hc j)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)) ∧
      ∃ Ψ : unitInterval ≃ₜ unitInterval,
        ∀ t : unitInterval, s.val.2⁻¹ • arc s.val.1 t = arc j (Ψ t) := by
  have hne : (mixedRetainedSide f (klein o) hc A s.val.1).Nonempty := by
    rw [← hrange]; exact ⟨arc s.val.1 0, 0, rfl⟩
  obtain ⟨j, hj⟩ := trueSeam_inverse_mate Γ o f hc C hInv' hclosure' hpoint' hsub' hcompact'
    A hAD' s hne
  let S i := mixedRetainedSide f (klein o) hc A i
  let M : S s.val.1 ≃ₜ S j :=
    { toFun := fun x => ⟨s.val.2⁻¹ • x.val,
        retained_side_matrix_maps Γ o f hc C hInv' hpoint' A hAD' hsat'
          s.val.2 s.val.1 j s.property.2 hj x⟩
      invFun := fun y => ⟨s.val.2 • y.val, by
        simpa only [inv_inv] using
          retained_side_matrix_maps Γ o f hc C hInv' hpoint' A hAD' hsat'
            s.val.2⁻¹ j s.val.1 hj (by simpa only [inv_inv] using s.property.2) y⟩
      left_inv := fun x => Subtype.ext (smul_inv_smul s.val.2 x.val)
      right_inv := fun y => Subtype.ext (inv_smul_smul s.val.2 y.val)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e (i) : unitInterval ≃ₜ S i :=
    (hemb i).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hrange i))
  refine ⟨j, hj, (e s.val.1).trans (M.trans (e j).symm), fun t => ?_⟩
  change _ = ((e j) ((e j).symm (M (e s.val.1 t)))).val
  rw [(e j).apply_symm_apply]
  rfl

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable {K : Type*} [TopologicalSpace K]

/-- Actual restriction of a given characteristic to the entire upstairs frontier. -/
def cutBoundaryMap (A : Set ℍ) (hA : IsClosed A) (q : C(A, K)) : C(frontier A, K) where
  toFun x := q ⟨x.val, hA.frontier_subset x.property⟩
  continuous_toFun := q.continuous.comp (continuous_subtype_val.subtype_mk _)

variable [T2Space K]
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hC : IsClosed C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hc : klein o ∈ interior (affineRegion f))
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f)) (hconv : GeodesicallyConvex C)
variable (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
variable (A : Set ℍ) (hA : IsCompact A) (hAD : A ⊆ fundamentalDomain Γ C o)
variable (hsat : ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
  OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → x ∈ A → y ∈ A)
variable (q : C(A, K))
variable (hq : ∀ x y : A, q x = q y ↔
  OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val)

include hInv hC hclosure hpoint hsub hcompact hconv ho hgeo hAD hsat hq in
/-- The genuine entire boundary quotient by the finite actual partial side maps is
homeomorphic to the characteristic's actual boundary image, with the exact quotient values. -/
theorem exists_cut_boundary_graph_homeomorph :
    ∃ H : Quotient (EqvGen.setoid (cutSideStep Γ o f hc (frontier A))) ≃ₜ
        range (cutBoundaryMap A hA.isClosed q),
      ∀ x : frontier A,
        (H (Quotient.mk (EqvGen.setoid (cutSideStep Γ o f hc (frontier A))) x)).val =
          cutBoundaryMap A hA.isClosed q x := by
  let b := cutBoundaryMap A hA.isClosed q
  let r : C(frontier A, range b) :=
    ⟨fun x => ⟨b x, ⟨x, rfl⟩⟩, b.continuous.subtype_mk _⟩
  have hs : Function.Surjective r := by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let _ : CompactSpace (frontier A) := isCompact_iff_compactSpace.mp
    (hA.of_isClosed_subset isClosed_frontier hA.isClosed.frontier_subset)
  have hr : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous hs
  have he (x y : frontier A) :
      EqvGen (cutSideStep Γ o f hc (frontier A)) x y ↔ r x = r y := by
    rw [← projection_eq_iff_cutSideEqv Γ o f hc C hInv hC hclosure hpoint hsub hcompact
      hconv ho hgeo (frontier A) (fun _ hx => hAD (hA.isClosed.frontier_subset hx))
      (cut_frontier_saturated Γ o C A hAD hsat hA.isClosed) x y]
    constructor
    · intro h
      apply Subtype.ext
      exact (hq _ _).mpr h
    · intro h
      exact (hq _ _).mp (congrArg Subtype.val h)
  let H := (Homeomorph.Quotient.congrRight
    (r := EqvGen.setoid (cutSideStep Γ o f hc (frontier A)))
    (r' := Setoid.ker r) he).trans (hr.homeomorph (f := r))
  exact ⟨H, fun _ => rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut
