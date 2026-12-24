import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Family

/-! Closed-lift separation is derived from the ORIGINAL closed-core maps,
not from interior disjointness or an ambient restricted-metric assertion. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open CutNeighborhood
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] in
lemma selected_component_closures_pairwise_disjoint
    (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)
    (hinj : ∀ i,InjOn (ambientMap Δ F (z i)) (coreImage Δ F (z i)))
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j)))) :
    Pairwise (fun C D : selectedComponents Δ F z =>
      Disjoint (componentClosure Δ F C.val) (componentClosure Δ F D.val)) := by
  intro C D hne
  apply Set.disjoint_left.mpr
  intro x hxC hxD
  obtain ⟨i,γ,hC⟩ := C.property
  obtain ⟨j,η,hD⟩ := D.property
  have hc : componentClosure Δ F C.val=
      (fun a : ℍ => γ • a) '' pieceDomain Δ F (z i) := by
    change closure C.val.val=_
    rw [hC]
    exact ((Homeomorph.smul (γ:SL(2,ℝ))).image_closure _).symm
  have hd : componentClosure Δ F D.val=
      (fun a : ℍ => η • a) '' pieceDomain Δ F (z j) := by
    change closure D.val.val=_
    rw [hD]
    exact ((Homeomorph.smul (η:SL(2,ℝ))).image_closure _).symm
  obtain ⟨a,ha,hea⟩ := hc.subset hxC
  obtain ⟨b,hb,heb⟩ := hd.subset hxD
  have he : OrbitSurface.projection Δ a=OrbitSurface.projection Δ b := by
    calc
      _=OrbitSurface.projection Δ (γ • a) := (OrbitSurface.projection_smul Δ γ a).symm
      _=OrbitSurface.projection Δ (η • b) := congrArg _ (hea.trans heb.symm)
      _=_ := OrbitSurface.projection_smul Δ η b
  by_cases hij : i=j
  · subst j
    have haH : OrbitSurface.projection (pieceGroup Δ F (z i)) a∈coreImage Δ F (z i) :=
      ⟨a,ha,rfl⟩
    have hbH : OrbitSurface.projection (pieceGroup Δ F (z i)) b∈coreImage Δ F (z i) :=
      ⟨b,hb,rfl⟩
    have heH := hinj i haH hbH (by simpa only [ambientMap_project] using he)
    obtain ⟨h,hh⟩ := (OrbitSurface.projection_eq_iff (pieceGroup Δ F (z i)) a b).mp heH
    let hΔ : Δ := ⟨h,pieceGroup_le Δ F (z i) h.property⟩
    have hγ : γ=η*hΔ := by
      apply IsCancelSMul.right_cancel _ _ a
      calc
        γ • a=x := hea
        _=η • b := heb.symm
        _=(η*hΔ) • a := by
          rw [mul_smul]
          exact congrArg (fun q : ℍ => η • q) hh.symm
    have hpres : (fun q : ℍ => hΔ • q) '' cutComponent Δ F (z i)=cutComponent Δ F (z i) :=
      (mem_pieceGroup_iff_stabilizes_component Δ F (z i) hΔ).mp h.property
    have hsets : C.val.val=D.val.val := by
      rw [hC,hD,hγ]
      calc
        (fun q : ℍ => (η*hΔ) • q) '' cutComponent Δ F (z i)=
            (fun q : ℍ => η • q) '' ((fun q : ℍ => hΔ • q) '' cutComponent Δ F (z i)) := by
          rw [Set.image_image]
          congr 1
          funext q
          exact mul_smul η hΔ q
        _=_ := congrArg (fun S : Set ℍ => (fun q : ℍ => η • q) '' S) hpres
    exact hne (Subtype.ext (Subtype.ext hsets))
  · have hpC : OrbitSurface.projection Δ a∈ambientMap Δ F (z i) '' coreImage Δ F (z i) :=
      ⟨OrbitSurface.projection (pieceGroup Δ F (z i)) a,⟨a,ha,rfl⟩,ambientMap_project Δ F (z i) a⟩
    have hpD : OrbitSurface.projection Δ b∈ambientMap Δ F (z j) '' coreImage Δ F (z j) :=
      ⟨OrbitSurface.projection (pieceGroup Δ F (z j)) b,⟨b,hb,rfl⟩,ambientMap_project Δ F (z j) b⟩
    exact Set.disjoint_left.mp (hpair hij) hpC (he.symm ▸ hpD)

end WP.V5.Stage1.FirstExteriorArc
