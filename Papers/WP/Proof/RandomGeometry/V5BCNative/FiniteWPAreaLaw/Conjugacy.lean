import Papers.WP.Proof.Local.AreaRootedClasses.AreaLaw

/-! True invariance of the FULL uniform-area pointed measured quotient law
under actual PSL conjugacy. No frame/IRS invariance or new law is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.FiniteWPAreaLaw
open MeasureTheory Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry WP.V5.Spectral.QuotientConjugacyProof

theorem surfaceGHPLaw_conjugate (C : QuotientClassicalGeometry) (Gamma Delta : CofiniteSurfaceGroup)
    (a : PSL2) (ha : Gamma.val.val.group.map (MulAut.conj a).toMonoidHom=Delta.val.val.group) :
    surfaceGHPLaw C Gamma=surfaceGHPLaw C Delta := by
  let e := conjugatePointIsometry Gamma.val Delta.val a ha (C.geometry Gamma.val) (C.geometry Delta.val)
  have hm := conjugatePoint_measurePreserving Gamma.val Delta.val a ha
    (C.geometry Gamma.val) (C.geometry Delta.val)
  change MeasurePreserving (e : OrbitSurface Gamma.val → OrbitSurface Delta.val)
    (area Gamma.val) (area Delta.val) at hm
  have hmass : area Gamma.val univ=area Delta.val univ := by
    have he := congrArg (fun mu : Measure (OrbitSurface Delta.val) => mu univ) hm.map_eq
    simpa only [Measure.map_apply hm.measurable MeasurableSet.univ,preimage_univ] using he
  have hroot : (areaRootLaw Gamma.val).map e=areaRootLaw Delta.val := by
    unfold areaRootLaw
    rw [Measure.map_smul _ hm.measurable.aemeasurable,hm.map_eq,hmass]
  have heq (x : OrbitSurface Gamma.val) :
      toProperGHP (quotientPointedAt C Gamma.val x)=
        toProperGHP (quotientPointedAt C Delta.val (e x)) := by
    apply Quot.sound (r := fun X Y : ProperPointedMeasured =>
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)
    exact ⟨e,rfl,hm.map_eq⟩
  rw [surfaceGHPLaw_eq_areaRoot C Gamma,surfaceGHPLaw_eq_areaRoot C Delta,←hroot,
    Measure.map_map (measurable_quotientClassAt C Delta.val) hm.measurable]
  congr 1
  funext x
  exact heq x

end WP.V5.Brownian.BC.FiniteWPAreaLaw
