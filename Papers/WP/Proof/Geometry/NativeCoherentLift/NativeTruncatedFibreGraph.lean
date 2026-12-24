import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedDirichlet
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletContactTranspose
import Papers.WP.Proof.Geometry.AffineFrontierSegments
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedCollapse
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedQuotientRetract
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeLiftFromRegularPatchFree
import Papers.WP.Proof.Topology.FiniteGraph.IntervalContactQuotient
import Papers.WP.Proof.Topology.FiniteGraph.RootedFreePresentation

/-! The exact finite affine pairings of the true truncated original cell.
The action on a contact preserves the original hyperbolic radius exactly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable {Γ : Subgroup PSL2}

/-- The contact itself is restricted to the same physical radius. -/
def nativeTruncatedContact (r : ℝ) (a : Γ) : Set ℍ :=
  closedBall UpperHalfPlane.I r ∩ nativeDirichletContact a

theorem klein_image_nativeTruncatedContact (r : ℝ) (a : Γ) :
    klein '' nativeTruncatedContact r a = klein '' nativeTruncatedDirichlet Γ r ∩
      {x : ℂ | kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I) x = 0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hC, hA⟩, rfl⟩
    exact ⟨⟨x, ⟨hx, hC⟩, rfl⟩, (dist_eq_iff_kleinDistanceForm_zero _ _ _).mp hA⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hA⟩
    exact ⟨x, ⟨hx.1, hx.2, (dist_eq_iff_kleinDistanceForm_zero _ _ _).mpr hA⟩, rfl⟩

theorem isCompact_klein_image_nativeTruncatedContact (r : ℝ) (a : Γ) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) (hr : 0 ≤ r) : IsCompact (klein '' nativeTruncatedContact r a) := by
  rw [klein_image_nativeTruncatedContact]
  obtain ⟨F, hF⟩ := klein_image_nativeTruncatedDirichlet Γ hTF r hr
  let f (b : F) := kleinComparisonAffine UpperHalfPlane.I (b.val • UpperHalfPlane.I)
  rw [hF]
  refine ((isCompact_closedBall _ _).inter_right (isClosed_affineRegion f)).inter_right ?_
  exact isClosed_eq (kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I)).continuous continuous_const

theorem convex_klein_image_nativeTruncatedContact (r : ℝ) (a : Γ) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) (hr : 0 ≤ r) : Convex ℝ (klein '' nativeTruncatedContact r a) := by
  rw [klein_image_nativeTruncatedContact]
  obtain ⟨F, hF⟩ := klein_image_nativeTruncatedDirichlet Γ hTF r hr
  rw [hF]
  refine ((convex_closedBall _ _).inter (convex_affineRegion _)).inter ?_
  let f := kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I)
  change Convex ℝ (f ⁻¹' ({0} : Set ℝ))
  exact (convex_singleton (0 : ℝ)).affine_preimage f.toAffineMap

theorem nativeContact_inv_radius_eq (a : Γ) (x : ℍ) (hx : x ∈ nativeDirichletContact a) :
    dist (a⁻¹ • x) UpperHalfPlane.I = dist x UpperHalfPlane.I := by
  let z := UpperHalfPlane.I
  have h := (isometry_smul ℍ (a : PSL2)).dist_eq (a⁻¹ • x) z
  change dist (a • (a⁻¹ • x)) (a • z) = dist (a⁻¹ • x) z at h
  rw [smul_inv_smul] at h
  exact h.symm.trans hx.2.symm

/-- The genuine inverse translates a truncated complete contact onto its
paired contact even when the contact reaches the truncating sphere. -/
def nativeTruncatedContactEquiv (r : ℝ) (a : Γ) :
    nativeTruncatedContact r a ≃ᵢ nativeTruncatedContact r a⁻¹ where
  toEquiv := {
    toFun := fun x => ⟨a⁻¹ • x.val, by
      refine ⟨?_, nativeContact_inv_mapsTo a x.property.2⟩
      change dist (a⁻¹ • x.val) UpperHalfPlane.I ≤ r
      rw [nativeContact_inv_radius_eq a x.val x.property.2]
      exact x.property.1⟩
    invFun := fun y => ⟨a • y.val, by
      have h : (a⁻¹)⁻¹ • y.val ∈ nativeTruncatedContact r (a⁻¹)⁻¹ := by
        refine ⟨?_, nativeContact_inv_mapsTo a⁻¹ y.property.2⟩
        change dist ((a⁻¹)⁻¹ • y.val) UpperHalfPlane.I ≤ r
        rw [nativeContact_inv_radius_eq a⁻¹ y.val y.property.2]
        exact y.property.1
      simpa only [inv_inv] using h⟩
    left_inv := fun x => Subtype.ext (smul_inv_smul a x.val)
    right_inv := fun x => Subtype.ext (inv_smul_smul a x.val) }
  isometry_toFun := fun x y => (isometry_smul ℍ ((a⁻¹ : Γ) : PSL2)).edist_eq x.val y.val

theorem exists_nativeTruncated_projection_fibres (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) (r : ℝ) :
    ∃ F : Finset Γ, ∀ x y : nativeTruncatedDirichlet Γ r,
      projection (nativeSurfaceGroup Γ hTF) x.val = projection (nativeSurfaceGroup Γ hTF) y.val ↔
      ∃ a ∈ F, x.val ∈ nativeTruncatedContact r a ∧ y.val = a⁻¹ • x.val := by
  obtain ⟨F, _, hBeyond⟩ := exists_nativeTruncatedDirichlet_comparisons Γ hTF r
  refine ⟨F, fun x y => ?_⟩
  let x' : nativeClosedDirichlet Γ := ⟨x.val, x.property.2⟩
  let y' : nativeClosedDirichlet Γ := ⟨y.val, y.property.2⟩
  rw [native_closed_dirichlet_fibre_contact Γ hTF x' y']
  constructor
  · rintro ⟨a, hA, hY⟩
    have hF : a ∈ F := by
      by_contra hn
      exact (hBeyond x.val x.property.1 a hn).ne hA
    exact ⟨a, hF, ⟨x.property.1, x.property.2, hA⟩, hY⟩
  · rintro ⟨a, _, hX, hY⟩
    exact ⟨a, hX.2.2, hY⟩

#print axioms nativeTruncatedContactEquiv
#print axioms exists_nativeTruncated_projection_fibres
#print axioms convex_klein_image_nativeTruncatedContact

end WP.V5.Stage1.CoherentLift

/-! The far boundary of the true truncated Dirichlet cell has exactly the
original finite side pairings. Its projected image is a finite graph and the
same radius patch strongly retracts onto it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.FiniteGraphPI1

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)

/-- The actual proper radius patch has a free fundamental group at its
original center. The proof uses its literal affine side maps and the exact
original orbit quotient, including any singleton contacts. -/
theorem exists_nativeRadiusPatch_freeFundamentalGroup {r : ℝ} (hr : 0 < r)
    (hP : nativeRadiusPatch Γ hTF r ≠ univ) :
    ∃ α : Type, Nonempty (FreeGroup α ≃* FundamentalGroup (nativeRadiusPatch Γ hTF r)
      (nativeRadiusPatchRoot Γ hTF r hr.le)) := by
  classical
  let G := nativeSurfaceGroup Γ hTF
  let K := nativeTruncatedDirichlet Γ r
  let Y := nativeRadiusPatch Γ hTF r
  let _ : T2Space (OrbitSurface G) := native_t2Space G
  obtain ⟨R,hRid,hRFibre,_,hFix,l,u,⟨E⟩⟩ := exists_nativeTruncated_collapse_with_interval Γ hTF hr hP
  let L := Icc l u
  let p (x : K) : Y := ⟨projection G x.val, mem_image_of_mem _ x.property.1⟩
  let point (t : L) : K := (E.symm t).val
  have hpoint : Continuous point := continuous_subtype_val.comp E.symm.continuous
  have hpinj : Function.Injective point := Subtype.val_injective.comp E.symm.injective
  let q : C(L,Y) := ⟨p ∘ point, ((continuous_projection G).comp
    (continuous_subtype_val.comp hpoint)).subtype_mk _⟩
  have hL : l ≤ u := by
    have hz : UpperHalfPlane.I ∈ K := by
      refine ⟨mem_closedBall_self hr.le, fun a => ?_⟩
      rw [dist_self]; exact dist_nonneg
    have h := (E ⟨R ⟨UpperHalfPlane.I,hz⟩,mem_range_self _⟩).property
    exact h.1.trans h.2
  have hκ : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  obtain ⟨F,hF⟩ := exists_nativeTruncated_projection_fibres Γ hTF r
  let J := {a : F // (a.val : Γ) ≠ 1}
  let a (j : J) : Γ := j.val.val
  let B (j : J) := nativeTruncatedContact r (a j)
  let A (j : J) : Set L := {t | (point t).val ∈ B j}
  let contactPoint (j : J) (x : B j) : K := ⟨x.val,x.property.1,x.property.2.1⟩
  let contactInRange (j : J) (x : B j) : range R := ⟨contactPoint j x,
    ⟨contactPoint j x,hFix (contactPoint j x) (a j) j.property x.property.2.2⟩⟩
  let contactParam (j : J) (x : B j) := E (contactInRange j x)
  have hContactParam (j : J) : Continuous (contactParam j) := E.continuous.comp
    ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  have hA (j : J) : A j = range (contactParam j) := by
    apply Subset.antisymm
    · intro t ht
      let x : B j := ⟨(point t).val,ht⟩
      refine ⟨x,?_⟩
      have h : contactInRange j x = E.symm t := Subtype.ext (Subtype.ext rfl)
      rw [show contactParam j x = E (contactInRange j x) from rfl,h,E.apply_symm_apply]
    · rintro _ ⟨x,rfl⟩
      change ((E.symm (E (contactInRange j x))).val).val ∈ B j
      rw [E.symm_apply_apply]
      exact x.property
  have hCompact (j : J) : IsCompact (A j) := by
    rw [hA]
    let _ : CompactSpace (B j) := isCompact_iff_compactSpace.mp (hκ.isCompact_iff.mpr
      (isCompact_klein_image_nativeTruncatedContact r (a j) hTF hr.le))
    exact isCompact_range (hContactParam j)
  have hConnected (j : J) : IsPreconnected (A j) := by
    rw [hA]
    let _ : PreconnectedSpace (B j) := isPreconnected_iff_preconnectedSpace.mp
      (hκ.isInducing.isPreconnected_image.mp (convex_klein_image_nativeTruncatedContact r (a j) hTF hr.le).isPreconnected)
    exact isPreconnected_range (hContactParam j)
  let PJ (j : J) (t : A j) : nativeTruncatedContact r (a j) := ⟨(point t.val).val,t.property⟩
  let PairPoint (j : J) (t : A j) : K := by
    let w := nativeTruncatedContactEquiv r (a j) (PJ j t)
    exact ⟨w.val,w.property.1,w.property.2.1⟩
  have hPairPoint (j : J) (t : A j) : (PairPoint j t).val = (a j)⁻¹ • (point t.val).val := rfl
  have hPairInRange (j : J) (t : A j) : PairPoint j t ∈ range R := by
    refine ⟨PairPoint j t,hFix (PairPoint j t) (a j)⁻¹ (inv_ne_one.mpr j.property) ?_⟩
    exact (nativeTruncatedContactEquiv r (a j) (PJ j t)).property.2.2
  let P (j : J) : C(A j,L) := ⟨fun t => E ⟨PairPoint j t,hPairInRange j t⟩, by
    have h : Continuous (fun t : A j => (a j)⁻¹ • (point t.val).val) :=
      (isometry_smul ℍ (((a j)⁻¹ : Γ) : PSL2)).continuous.comp
        (continuous_subtype_val.comp (hpoint.comp continuous_subtype_val))
    exact E.continuous.comp ((h.subtype_mk _).subtype_mk _)⟩
  have hPPoint (j : J) (t : A j) : point (P j t) = PairPoint j t :=
    congrArg Subtype.val (E.symm_apply_apply _)
  have hPinj (j : J) : Function.Injective (P j) := by
    intro t t' he
    have he₀ : (a j)⁻¹ • (point t.val).val = (a j)⁻¹ • (point t'.val).val := by
      simpa only [hPPoint,hPairPoint] using congrArg (fun z => (point z).val) he
    apply Subtype.ext
    apply hpinj
    apply Subtype.ext
    have he₁ := congrArg (fun x : ℍ => a j • x) he₀
    simpa only [smul_inv_smul] using he₁
  have hPNo (j : J) (t : A j) : P j t ≠ t.val := by
    intro he
    have hFixed : (a j)⁻¹ • (point t.val).val = (point t.val).val := by
      rw [← hPairPoint, ← hPPoint,he]
    apply j.property
    have hOne : (a j)⁻¹ = 1 := WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ
      (fun b hb => by obtain ⟨n,hn,hn'⟩ := hb.exists_pow_eq_one; exact hTF b n hn hn') _ _ hFixed
    exact inv_eq_one.mp hOne
  have hPProj (j : J) (t : A j) : q (P j t) = q t.val := by
    apply Eq.symm
    apply Subtype.ext
    apply (hF (point t.val) (point (P j t))).mpr
    exact ⟨a j,j.val.property,t.property,(congrArg Subtype.val (hPPoint j t)).trans (hPairPoint j t)⟩
  have hFin (x : L) : (q ⁻¹' {q x}).Finite := by
    let f (y : L) := (point y).val
    refine Set.Finite.of_finite_image (f := f) ?_ (Subtype.val_injective.comp hpinj).injOn
    refine (F.finite_toSet.image (fun b : Γ => b⁻¹ • (point x).val)).subset ?_
    rintro _ ⟨y,hy,rfl⟩
    have he : q y = q x := hy
    obtain ⟨b,hb,_,h⟩ := (hF (point x) (point y)).mp (congrArg Subtype.val he.symm)
    exact ⟨b,hb,h.symm⟩
  have hPair (x y : L) (he : q x = q y) (hne : x ≠ y) :
      ∃ (j : J) (hx : x ∈ A j), P j ⟨x,hx⟩ = y := by
    obtain ⟨b,hb,hBx,hBy⟩ := (hF (point x) (point y)).mp (congrArg Subtype.val he)
    have h1 : b ≠ 1 := by
      intro hz
      exact hne (hpinj (Subtype.ext (by simpa only [hz,inv_one,one_smul] using hBy.symm)))
    let j : J := ⟨⟨b,hb⟩,h1⟩
    refine ⟨j,hBx,hpinj (Subtype.ext ?_)⟩
    exact (congrArg Subtype.val (hPPoint j ⟨x,hBx⟩)).trans ((hPairPoint j ⟨x,hBx⟩).trans hBy.symm)
  obtain ⟨C,hFinite,hHigh⟩ := exists_finiteGraphCW_of_interval_contacts hL q A P
    hCompact hConnected hFin hPinj hPNo hPProj hPair
  have hRange : range q = range (fun x : range R => p x.val) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨E.symm x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨E x,congrArg (fun z : range R => p z.val) (E.symm_apply_apply x)⟩
  have hSDR : Nonempty (Hatcher.StrongDeformationRetract
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range q,Y))) := by
    rw [hRange]
    exact nativeRadiusPatch_strongDeformationRetract_range Γ hTF hr R hRid hRFibre
  obtain ⟨S⟩ := hSDR
  let x := nativeRadiusPatchRoot Γ hTF r hr.le
  let _ : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let _ : PreconnectedSpace (range q) := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range q.continuous)
  letI : CWComplex (univ : Set (range q)) := C
  letI : CWComplex.Finite (univ : Set (range q)) := hFinite
  obtain ⟨α,⟨e⟩⟩ := exists_cwGraph_freeFundamentalGroup hHigh (S.retract x)
  exact ⟨α,⟨e.trans (Hatcher.fundamentalGroupMulEquivOfHomotopyEquiv S.toHomotopyEquiv x).symm⟩⟩

/-- The actual noncompact branch at its original unqualified type. -/
theorem exists_real_lifting_hom_of_native_noncompact
    (hNC : ¬ CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))) :
    ∃ lift : Γ →* SL(2, ℝ), ∀ a : Γ, (QuotientGroup.mk (lift a) : PSL2) = (a : PSL2) :=
  exists_real_lifting_hom_of_nativeRegularPatch_free Γ hTF hNC
    (fun _ hr hP _ _ => exists_nativeRadiusPatch_freeFundamentalGroup Γ hTF hr hP)

#print axioms exists_nativeRadiusPatch_freeFundamentalGroup
#print axioms exists_real_lifting_hom_of_native_noncompact

end WP.V5.Stage1.CoherentLift
