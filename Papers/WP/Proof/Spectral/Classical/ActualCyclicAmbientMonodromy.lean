import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy

/-! Cyclic ambient images of open regions commute with quotient monodromy and homeomorphisms. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Stage1.CyclicFaces

/-- The image in the ambient fundamental group of the inclusion of a region. -/
def ambientFundamentalGroupImage {X : Type*} [TopologicalSpace X] (U : Set X) (x : U) :
    Subgroup (FundamentalGroup X x.val) :=
  (FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) rfl).range

/-- A cyclic ambient fundamental group image gives a cyclic computed
monodromy image, including for a compact region. -/
theorem actual_subregionDeckGroup_eq_zpowers_of_cyclic_ambient_image
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U)
    (hCyclic : IsCyclic (ambientFundamentalGroupImage U ⟨_,hx⟩)) :
    ∃ g : Γ, subregionDeckGroup Γ U x hx = Subgroup.zpowers g := by
  let I := FundamentalGroup.mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ :
    C(U, OrbitSurface Γ)) (x := (⟨OrbitSurface.projection Γ x,hx⟩ : U)) rfl
  let K := (Loops.fundamentalGroupEquiv Γ x).toMonoidHom
  let F := K.comp I.range.subtype
  let : IsCyclic I.range := hCyclic
  have hF : F.range = (subregionMonodromy Γ U x hx).range := by
    ext a
    constructor
    · rintro ⟨⟨b,q,rfl⟩,h⟩
      exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      exact ⟨⟨I q,⟨q,rfl⟩⟩,h⟩
  let : IsCyclic (subregionMonodromy Γ U x hx).range := hF ▸
    isCyclic_of_surjective F.rangeRestrict F.rangeRestrict_surjective
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := (subregionMonodromy Γ U x hx).range)
  let g : Γ := z.val.unop
  have hDeck : subregionDeckGroup Γ U x hx = Subgroup.zpowers g := by
    ext a
    change MulOpposite.op a ∈ (subregionMonodromy Γ U x hx).range ↔ a ∈ Subgroup.zpowers g
    constructor
    · intro ha
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨MulOpposite.op a,ha⟩)
      refine Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩
      have h := congrArg (fun y : (subregionMonodromy Γ U x hx).range => y.val.unop) hn
      simpa only [g, Subgroup.coe_zpow, MulOpposite.unop_zpow, MulOpposite.unop_op] using h
    · intro ha
      obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      rw [MulOpposite.op_zpow]
      have hg : MulOpposite.op g ∈ (subregionMonodromy Γ U x hx).range := by
        simpa only [g, MulOpposite.op_unop] using z.property
      exact Subgroup.zpow_mem _ hg n
  exact ⟨g,hDeck⟩

/-- An ambient homeomorphism preserves cyclicity of the region inclusion image. -/
theorem cyclicAmbientImage_of_homeomorph_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (U : Set X) (x : U)
    (h : IsCyclic (ambientFundamentalGroupImage (e '' U)
      ⟨e x.val,mem_image_of_mem e x.property⟩)) :
    IsCyclic (ambientFundamentalGroupImage U x) := by
  let YU := e '' U
  let F : C(U,YU) := ⟨fun p => ⟨e p.val,mem_image_of_mem e p.property⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let y := F x
  let j : C(YU,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let j₀ : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let I := FundamentalGroup.mapOfEq j (x := y) rfl
  let I₀ := FundamentalGroup.mapOfEq j₀ (x := x) rfl
  let E : C(Y,X) := ⟨e.symm, e.symm.continuous⟩
  let K := FundamentalGroup.mapOfEq E
    (x := y.val) (e.symm_apply_apply x.val)
  let J := K.comp I.range.subtype
  let : IsCyclic I.range := h
  let : IsCyclic J.range := isCyclic_of_surjective J.rangeRestrict J.rangeRestrict_surjective
  change IsCyclic I₀.range
  apply Subgroup.isCyclic_of_le (H' := J.range)
  rintro q ⟨p,rfl⟩
  induction p using Quotient.inductionOn with
  | h p =>
      let d := FundamentalGroup.fromPath ⟦p.map F.continuous⟧
      refine ⟨⟨I d,⟨d,rfl⟩⟩,?_⟩
      change K (I d) = I₀ (FundamentalGroup.fromPath ⟦p⟧)
      simp only [K,I,I₀,d,FundamentalGroup.mapOfEq_apply,
        ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      exact e.symm_apply_apply (p t).val

/-- A region contained in a subspace with cyclic fundamental group has
cyclic image in the ambient fundamental group. -/
theorem ambientFundamentalGroupImage_isCyclic_of_subset
    {X : Type*} [TopologicalSpace X] {U V : Set X} (hUV : U ⊆ V) (x : U)
    (hCyclic : IsCyclic (FundamentalGroup V ⟨x.val,hUV x.property⟩)) :
    IsCyclic (ambientFundamentalGroupImage U x) := by
  let y : V := ⟨x.val,hUV x.property⟩
  let j : C(V,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let j₀ : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let f : C(U,V) := ⟨fun p => ⟨p.val,hUV p.property⟩,continuous_subtype_val.subtype_mk _⟩
  let I := FundamentalGroup.mapOfEq j (x := y) rfl
  let I₀ := FundamentalGroup.mapOfEq j₀ (x := x) rfl
  let : IsCyclic (FundamentalGroup V y) := hCyclic
  let : IsCyclic I.range := isCyclic_of_surjective I.rangeRestrict I.rangeRestrict_surjective
  change IsCyclic I₀.range
  apply Subgroup.isCyclic_of_le (H' := I.range)
  rintro q ⟨p,rfl⟩
  induction p using Quotient.inductionOn with
  | h p =>
      let d : FundamentalGroup V y := FundamentalGroup.fromPath ⟦p.map f.continuous⟧
      refine ⟨d,?_⟩
      have hp : (p.map f.continuous).map j.continuous = p.map j₀.continuous := by
        ext t
        rfl
      change FundamentalGroup.mapOfEq j (x := y) rfl (FundamentalGroup.fromPath ⟦p.map f.continuous⟧) =
        FundamentalGroup.mapOfEq j₀ (x := x) rfl (FundamentalGroup.fromPath ⟦p⟧)
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      change ((Path.Homotopic.Quotient.mk (p.map f.continuous)).map j).cast rfl rfl =
        ((Path.Homotopic.Quotient.mk p).map j₀).cast rfl rfl
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, hp]

end WP.V5.Spectral.Classical
