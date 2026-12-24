import Papers.WP.Proof.Local.WordLines.RawRanges

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.External.HyperbolicPacking WP.V5.Stage1

def wordLineAt (Gamma : SurfaceGroup) (W : Finset PSL2) (i : axialWords W × Deck Gamma) : Set ℍ :=
  (fun z : ℍ => (i.2 : PSL2) • z) '' axisSet i.1.val

theorem rawAxis_translate_mem_liftLines (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]
    (u : PrimitiveAxis (DeckGroup Delta) univ) (F : Finset (Classes.Primitive Delta))
    (hu : Classes.classOf Delta u ∈ F) (a : Delta) :
    (fun z : ℍ => a • z) '' range u.axis ∈ liftLines Delta F := by
  let v := Classes.representative Delta (Classes.classOf Delta u)
  have hrel : conjugateOrInverse v.deck u.deck :=
    (Classes.class_eq_iff Delta v u).mp (Classes.class_representative Delta (Classes.classOf Delta u))
  obtain ⟨c,hc⟩ := raw_axis_range_deck_translate Delta v u hrel
  refine ⟨Classes.classOf Delta u,hu,a*c,?_⟩
  rw [hc]
  simp only [v,axisLift,image_image,mul_smul]

theorem native_raw_axis_translate_eq_wordLine (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (W : Finset PSL2) (D : WordRootFamily Gamma W) (w : axialWords W) (a : l.group) :
    (fun z : ℍ => a • z) '' range (nativePrimitiveAxis Gamma l (D w).root).axis =
      wordLineAt Gamma W (w,l.equivalence a) := by
  change (fun z : ℍ => a • z) '' range (D w).root.axis =
    (fun z : ℍ => (l.equivalence a : PSL2) • z) '' axisSet w.val
  rw [(D w).axisSet_eq]
  apply congrArg (fun f : ℍ → ℍ => f '' range (D w).root.axis)
  funext z
  exact (CoherentLift.lift_action (Deck Gamma) l a z).symm

/-- Equality of the ACTUAL complete line families, before taking their
unions or counting paths. Every translating element remains in the same
actual group; repeated word/class labels do not impose false injectivity. -/
theorem wordLine_family_eq_native (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (W : Finset PSL2) (D : WordRootFamily Gamma W) :
    range (wordLineAt Gamma W) = liftLines l.group (wordCatalogue Gamma l W D) := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  ext L
  constructor
  · rintro ⟨⟨w,g⟩,rfl⟩
    let a := l.equivalence.symm g
    have he := native_raw_axis_translate_eq_wordLine Gamma l W D w a
    simp only [a,MulEquiv.apply_symm_apply] at he
    rw [←he]
    exact rawAxis_translate_mem_liftLines l.group _ _
      (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩) a
  · rintro ⟨c,hc,b,rfl⟩
    obtain ⟨w,_hw,rfl⟩ := Finset.mem_image.mp hc
    let u := nativePrimitiveAxis Gamma l (D w).root
    let v := Classes.representative l.group (Classes.classOf l.group u)
    have hrel : conjugateOrInverse u.deck v.deck := Classes.relation_symm l.group
      ((Classes.class_eq_iff l.group v u).mp (Classes.class_representative l.group (Classes.classOf l.group u)))
    obtain ⟨a,ha⟩ := raw_axis_range_deck_translate l.group u v hrel
    have he : axisLift l.group (wordClass Gamma l W D w) b =
        wordLineAt Gamma W (w,l.equivalence (b*a)) := by
      calc
        _ = (fun z : ℍ => (b*a) • z) '' range u.axis := by
          change (fun z : ℍ => b • z) '' range v.axis = _
          rw [ha]
          simp only [image_image,mul_smul]
        _ = _ := native_raw_axis_translate_eq_wordLine Gamma l W D w (b*a)
    exact ⟨(w,l.equivalence (b*a)),he.symm⟩

end WP.V5.Local.WordLines
