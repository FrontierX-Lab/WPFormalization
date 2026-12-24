import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainCountable

/-! The smooth curve, with no nodes to identify, presents its own single component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale
variable {g n : ℕ}

theorem smooth_splittable (hr : 2 < 2 * g + n) (C : Physical.Object g n)
    [Smooth C.prestable.projection] : Splittable C := by
  let _ := C.prestable.lfp
  let P : PlainPiece C := {
    genus := g
    marks := n
    stable := hr
    model := C
    smooth := inferInstance
    arrow := 𝟙 _
    ground := Category.id_comp _
    regular := by
      intro p hp
      rw [Category.comp_id,Scheme.Hom.smoothLocus_eq_top]
      refine ⟨trivial,fun j hj => hp ⟨j,?_⟩⟩
      exact Surface.ext hj.symm
  }
  have hP (x : P.Core) : (P.project x).val = x.val.point := Category.comp_id _
  let A : PlainSplit C 0 := {
    piece := fun _ => P
    index := fun _ => 0
    label := fun j _ => (Fin.eq_zero j).symm
    cover := by
      intro x
      let p : Surface hr C := ⟨x.val,x.property.1⟩
      have hp : p ∈ punctured hr C := by
        rintro ⟨j,hj⟩
        exact x.property.2.2 j (congrArg Surface.point hj.symm)
      exact ⟨⟨p,hp⟩,Subtype.ext (hP _)⟩
    inj := by
      intro j a b hab
      apply Subtype.ext
      apply Surface.ext
      exact (hP a).symm.trans ((congrArg Subtype.val hab).trans (hP b))
    localIndex := fun _ _ _ => Eventually.of_forall fun _ => rfl
    lift := by
      intro j a z ha
      have he := funext fun w => hP (a w)
      rwa [← he]
  }
  refine ⟨0,A,fun _ => Category.id_comp _,fun i => ⟨⟨0,i⟩,Category.comp_id _⟩,?_⟩
  intro Y b _
  refine ⟨b 0,?_,?_⟩
  · intro j
    rw [Fin.eq_zero j]
    exact Category.id_comp _
  intro f hf
  exact (Category.id_comp f).symm.trans (hf 0)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
