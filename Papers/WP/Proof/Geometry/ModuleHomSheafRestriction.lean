import Papers.WP.Proof.Geometry.LocallyFreeModuleHomSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
namespace WP.Geometry.ModuleHomSheaf.Restriction

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules)

/-- Restrict every actual O-linear component along the ORIGINAL open immersion.
The scalar change is the original structure-sheaf appIso, not a transition cocycle. -/
def forward (U : X.Opens) (a : HomSection Y M N (f ''ᵁ U)) :
    HomSection X (M.restrict f) (N.restrict f) U where
  val.app V := ModuleCat.ofHom
    { toFun := a.val.app (op (Over.mk (homOfLE (f.image_mono V.unop.hom.le))))
      map_add' := map_add _
      map_smul' := by
        intro r x
        let ai := a.val.app (op (Over.mk (homOfLE (f.image_mono V.unop.hom.le))))
        change ai ((f.appIso V.unop.left).inv r •
            (show Γ(M, f ''ᵁ V.unop.left) from x)) =
          (f.appIso V.unop.left).inv r •
            (show Γ(N, f ''ᵁ V.unop.left) from ai x)
        exact ai.hom.map_smul _ _ }
  val.naturality := by
    intro V W g
    ext x
    let h : Over.mk (homOfLE (f.image_mono W.unop.hom.le)) ⟶
        Over.mk (homOfLE (f.image_mono V.unop.hom.le)) :=
      Over.homMk (f.opensFunctor.map g.unop.left)
    exact PresheafOfModules.naturality_apply a.val h.op x

@[simp] theorem forward_app (U : X.Opens) (a : HomSection Y M N (f ''ᵁ U))
    (V : (Over U)ᵒᵖ) (x : ((M.restrict f).over U).val.obj V) :
    (forward f M N U a).val.app V x =
      a.val.app (op (Over.mk (homOfLE (f.image_mono V.unop.hom.le)))) x := rfl

theorem forward_smul (U : X.Opens) (r : Γ(Y, f ''ᵁ U))
    (a : HomSection Y M N (f ''ᵁ U)) :
    forward f M N U (r • a) = (f.appIso U).hom r • forward f M N U a := by
  ext V x
  rw [forward_app, smul_app, smul_app, forward_app]
  let y : Γ(N, f ''ᵁ V.unop.left) :=
    a.val.app (op (Over.mk (homOfLE (f.image_mono V.unop.hom.le)))) x
  change Y.presheaf.map (homOfLE (f.image_mono V.unop.hom.le)).op r • y =
    (f.appIso V.unop.left).inv
      (X.presheaf.map V.unop.hom.op ((f.appIso U).hom r)) • y
  have hn := ConcreteCategory.congr_hom (f.appIso_hom_naturality V.unop.hom.op) r
  change (f.appIso V.unop.left).hom
      (Y.presheaf.map (homOfLE (f.image_mono V.unop.hom.le)).op r) =
    X.presheaf.map V.unop.hom.op ((f.appIso U).hom r) at hn
  rw [← hn]
  simp


theorem forward_restrict {U V : X.Opens} (h : V ≤ U)
    (a : HomSection Y M N (f ''ᵁ U)) :
    forward f M N V (restrict Y M N (f.image_mono h) a) =
      restrict X (M.restrict f) (N.restrict f) h (forward f M N U a) := by
  ext A x
  change a.val.app (op (Over.mk
      (homOfLE (f.image_mono A.unop.hom.le) ≫ homOfLE (f.image_mono h)))) x =
    a.val.app (op (Over.mk (homOfLE (f.image_mono (A.unop.hom.le.trans h))))) x
  exact congrArg (fun k : f ''ᵁ A.unop.left ⟶ f ''ᵁ U =>
    (show Γ(N, f ''ᵁ A.unop.left) from a.val.app (op (Over.mk k)) x))
      (Subsingleton.elim _ _)

theorem image_preimage_of_le (U : X.Opens) (V : Y.Opens) (hV : V ≤ f ''ᵁ U) :
    f ''ᵁ (f ⁻¹ᵁ V) = V := by
  rw [f.image_preimage_eq_opensRange_inf,
    inf_eq_right.mpr (hV.trans (f.image_le_opensRange U))]

theorem preimage_le (U : X.Opens) (V : Y.Opens) (hV : V ≤ f ''ᵁ U) : f ⁻¹ᵁ V ≤ U := by
  calc
    f ⁻¹ᵁ V ≤ f ⁻¹ᵁ (f ''ᵁ U) := f.preimage_mono hV
    _ = U := f.preimage_image_eq U

/-- A genuine map on X, expressed on the image, is linear for the original Y-ring
because the ACTUAL appIso is invertible. -/
def imageLinear (U : X.Opens) (b : HomSection X (M.restrict f) (N.restrict f) U)
    (W : X.Opens) (hW : W ≤ U) : Γ(M, f ''ᵁ W) →ₗ[Γ(Y, f ''ᵁ W)] Γ(N, f ''ᵁ W) where
  toFun := b.val.app (op (Over.mk (homOfLE hW)))
  map_add' := map_add _
  map_smul' := by
    intro r x
    let bw := b.val.app (op (Over.mk (homOfLE hW)))
    have h := bw.hom.map_smul ((f.appIso W).hom r) x
    change bw ((f.appIso W).inv ((f.appIso W).hom r) • x) =
      (f.appIso W).inv ((f.appIso W).hom r) •
        (show Γ(N, f ''ᵁ W) from bw x) at h
    simpa using h

theorem imageLinear_naturality (U : X.Opens)
    (b : HomSection X (M.restrict f) (N.restrict f) U)
    (W V : X.Opens) (hW : W ≤ U) (hV : V ≤ U) (g : W ≤ V)
    (x : Γ(M, f ''ᵁ V)) :
    imageLinear f M N U b W hW
        (M.presheaf.map (homOfLE (f.image_mono g)).op x) =
      N.presheaf.map (homOfLE (f.image_mono g)).op (imageLinear f M N U b V hV x) := by
  let h : Over.mk (homOfLE hW) ⟶ Over.mk (homOfLE hV) := Over.homMk (homOfLE g)
  exact PresheafOfModules.naturality_apply b.val h.op x

/-- Actual inverse component on EVERY Y-subopen of the image, with genuine scalar linearity. -/
def backwardComponent (U : X.Opens)
    (b : HomSection X (M.restrict f) (N.restrict f) U)
    (V : Y.Opens) (hV : V ≤ f ''ᵁ U) : Γ(M, V) →ₗ[Γ(Y, V)] Γ(N, V) := by
  let W := f ⁻¹ᵁ V
  let α : f ''ᵁ W ⟶ V := homOfLE (f.image_preimage_le V)
  let β : V ⟶ f ''ᵁ W := homOfLE (image_preimage_of_le f U V hV).ge
  let L := imageLinear f M N U b W (preimage_le f U V hV)
  exact
    { toFun := fun x => N.presheaf.map β.op (L (M.presheaf.map α.op x))
      map_add' := by intro x y; simp only [map_add]
      map_smul' := by
        intro r x
        change N.presheaf.map β.op (L (M.presheaf.map α.op (r • x))) =
          r • N.presheaf.map β.op (L (M.presheaf.map α.op x))
        rw [M.map_smul, L.map_smul, N.map_smul]
        have he : α.op ≫ β.op = 𝟙 (op V) := Subsingleton.elim _ _
        rw [← Y.presheaf.map_comp_apply, he, Y.presheaf.map_id]
        rfl }

@[simp] theorem backwardComponent_apply (U : X.Opens)
    (b : HomSection X (M.restrict f) (N.restrict f) U)
    (V : Y.Opens) (hV : V ≤ f ''ᵁ U) (x : Γ(M, V)) :
    backwardComponent f M N U b V hV x =
      N.presheaf.map (homOfLE (image_preimage_of_le f U V hV).ge).op
        (b.val.app (op (Over.mk (homOfLE (preimage_le f U V hV))))
          (M.presheaf.map (homOfLE (f.image_preimage_le V)).op x)) := rfl


/-- Naturality of the inverse uses the original restricted morphism, before forgetting scalars. -/
theorem backwardComponent_naturality (U : X.Opens)
    (b : HomSection X (M.restrict f) (N.restrict f) U)
    (W V : Y.Opens) (hW : W ≤ f ''ᵁ U) (hV : V ≤ f ''ᵁ U) (g : W ≤ V)
    (x : Γ(M, V)) :
    backwardComponent f M N U b W hW (M.presheaf.map (homOfLE g).op x) =
      N.presheaf.map (homOfLE g).op (backwardComponent f M N U b V hV x) := by
  let w := f ⁻¹ᵁ W
  let v := f ⁻¹ᵁ V
  let αW : f ''ᵁ w ⟶ W := homOfLE (f.image_preimage_le W)
  let βW : W ⟶ f ''ᵁ w := homOfLE (image_preimage_of_le f U W hW).ge
  let αV : f ''ᵁ v ⟶ V := homOfLE (f.image_preimage_le V)
  let βV : V ⟶ f ''ᵁ v := homOfLE (image_preimage_of_le f U V hV).ge
  let i : f ''ᵁ w ⟶ f ''ᵁ v := homOfLE (f.image_mono (f.preimage_mono g))
  let Lw := imageLinear f M N U b w (preimage_le f U W hW)
  let Lv := imageLinear f M N U b v (preimage_le f U V hV)
  change N.presheaf.map βW.op (Lw (M.presheaf.map αW.op (M.presheaf.map (homOfLE g).op x))) =
    N.presheaf.map (homOfLE g).op (N.presheaf.map βV.op (Lv (M.presheaf.map αV.op x)))
  have heM : (homOfLE g).op ≫ αW.op = αV.op ≫ i.op := Subsingleton.elim _ _
  have hx : M.presheaf.map αW.op (M.presheaf.map (homOfLE g).op x) =
      M.presheaf.map i.op (M.presheaf.map αV.op x) := by
    rw [← M.presheaf.map_comp_apply, heM, M.presheaf.map_comp_apply]
  have hn : Lw (M.presheaf.map i.op (M.presheaf.map αV.op x)) =
      N.presheaf.map i.op (Lv (M.presheaf.map αV.op x)) :=
    imageLinear_naturality f M N U b w v (preimage_le f U W hW)
      (preimage_le f U V hV) (f.preimage_mono g) (M.presheaf.map αV.op x)
  rw [hx, hn]
  have heN : i.op ≫ βW.op = βV.op ≫ (homOfLE g).op := Subsingleton.elim _ _
  rw [← N.presheaf.map_comp_apply, heN, N.presheaf.map_comp_apply]

/-- Whole inverse local O-linear arrow on the ORIGINAL Y-open image. -/
def backward (U : X.Opens) (b : HomSection X (M.restrict f) (N.restrict f) U) :
    HomSection Y M N (f ''ᵁ U) where
  val.app V := ModuleCat.ofHom (backwardComponent f M N U b V.unop.left V.unop.hom.le)
  val.naturality := by
    intro V W g
    ext x
    exact backwardComponent_naturality f M N U b W.unop.left V.unop.left
      W.unop.hom.le V.unop.hom.le g.unop.left.le x

@[simp] theorem backward_app (U : X.Opens)
    (b : HomSection X (M.restrict f) (N.restrict f) U)
    (V : (Over (f ''ᵁ U))ᵒᵖ) (x : (M.over (f ''ᵁ U)).val.obj V) :
    (backward f M N U b).val.app V x =
      backwardComponent f M N U b V.unop.left V.unop.hom.le x := rfl

theorem backward_forward (U : X.Opens) (a : HomSection Y M N (f ''ᵁ U)) :
    backward f M N U (forward f M N U a) = a := by
  ext V x
  let W := f ⁻¹ᵁ V.unop.left
  let α : f ''ᵁ W ⟶ V.unop.left := homOfLE (f.image_preimage_le V.unop.left)
  let β : V.unop.left ⟶ f ''ᵁ W :=
    homOfLE (image_preimage_of_le f U V.unop.left V.unop.hom.le).ge
  let hW := preimage_le f U V.unop.left V.unop.hom.le
  let h : Over.mk (homOfLE (f.image_mono hW)) ⟶ V.unop := Over.homMk α
  have hn : a.val.app (op (Over.mk (homOfLE (f.image_mono hW))))
      (M.presheaf.map α.op x) = N.presheaf.map α.op (a.val.app V x) :=
    PresheafOfModules.naturality_apply a.val h.op x
  change N.presheaf.map β.op
      (a.val.app (op (Over.mk (homOfLE (f.image_mono hW)))) (M.presheaf.map α.op x)) =
    a.val.app V x
  rw [hn, ← N.presheaf.map_comp_apply]
  have he : α.op ≫ β.op = 𝟙 (op V.unop.left) := Subsingleton.elim _ _
  rw [he, N.presheaf.map_id]
  rfl

theorem forward_backward (U : X.Opens)
    (b : HomSection X (M.restrict f) (N.restrict f) U) :
    forward f M N U (backward f M N U b) = b := by
  ext V x
  let W := V.unop.left
  let T := f ⁻¹ᵁ (f ''ᵁ W)
  let d : T ⟶ W := homOfLE (f.preimage_image_eq W).le
  let hT := preimage_le f U (f ''ᵁ W) (f.image_mono V.unop.hom.le)
  let α : f ''ᵁ T ⟶ f ''ᵁ W := homOfLE (f.image_preimage_le (f ''ᵁ W))
  let β : f ''ᵁ W ⟶ f ''ᵁ T :=
    homOfLE (image_preimage_of_le f U (f ''ᵁ W) (f.image_mono V.unop.hom.le)).ge
  let h : Over.mk (homOfLE hT) ⟶ V.unop := Over.homMk d
  have hn : b.val.app (op (Over.mk (homOfLE hT))) (M.presheaf.map α.op x) =
      N.presheaf.map α.op (b.val.app V x) := by
    have hn := PresheafOfModules.naturality_apply b.val h.op x
    change b.val.app (op (Over.mk (homOfLE hT)))
        (M.presheaf.map (f.opensFunctor.map d).op x) =
      N.presheaf.map (f.opensFunctor.map d).op (b.val.app V x) at hn
    have he : f.opensFunctor.map d = α := Subsingleton.elim _ _
    simpa only [he] using hn
  change N.presheaf.map β.op
      (b.val.app (op (Over.mk (homOfLE hT))) (M.presheaf.map α.op x)) = b.val.app V x
  rw [hn, ← N.presheaf.map_comp_apply]
  have he : α.op ≫ β.op = 𝟙 (op (f ''ᵁ W)) := Subsingleton.elim _ _
  rw [he, N.presheaf.map_id]
  rfl

/-- A real O(U)-linear equivalence on the actual restricted Hom sheaf's sections. -/
def componentEquiv (U : X.Opens) :
    Γ((homSheaf Y M N).restrict f, U) ≃ₗ[Γ(X, U)]
      Γ(homSheaf X (M.restrict f) (N.restrict f), U) where
  toFun := forward f M N U
  invFun := backward f M N U
  left_inv := backward_forward f M N U
  right_inv := forward_backward f M N U
  map_add' := by
    intro a b
    let a' : HomSection Y M N (f ''ᵁ U) := a
    let b' : HomSection Y M N (f ''ᵁ U) := b
    change forward f M N U (a' + b') = forward f M N U a' + forward f M N U b'
    ext V x
    rfl
  map_smul' := by
    intro r a
    let a' : HomSection Y M N (f ''ᵁ U) := a
    change forward f M N U ((f.appIso U).inv r • a') = r • forward f M N U a'
    rw [forward_smul]
    simp

/-- Actual internal Hom commutes with restriction, on whole O-module sheaves. -/
def restrictionIso : (homSheaf Y M N).restrict f ≅
    homSheaf X (M.restrict f) (N.restrict f) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => (componentEquiv f M N U.unop).toModuleIso)
      (by
        intro U V g
        ext a
        exact forward_restrict f M N g.unop.le a))

@[simp] theorem restrictionIso_hom_app (U : X.Opens)
    (a : Γ((homSheaf Y M N).restrict f, U)) :
    (restrictionIso f M N).hom.val.app (op U) a = forward f M N U a := rfl

/-- Locality is natural for entire pre/postcomposition arrows. -/
theorem restrictionIso_naturality {M' N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N') :
    (Scheme.Modules.restrictFunctor f).map (mapHom Y M N a b) ≫
      (restrictionIso f M' N').hom =
    (restrictionIso f M N).hom ≫ mapHom X (M.restrict f) (N.restrict f)
      ((Scheme.Modules.restrictFunctor f).map a) ((Scheme.Modules.restrictFunctor f).map b) := by
  ext U φ
  rfl

end WP.Geometry.ModuleHomSheaf.Restriction
