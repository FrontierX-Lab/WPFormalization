import Papers.WP.Proof.Local.BasedCarrier.ClosedWordCatalog
import Papers.WP.Proof.Local.CoreEndsDictionary.LegacyInstances

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking

def conjugateAxis (Gamma : SurfaceGroup) (g : Deck Gamma) (a : PSLAxis Gamma) : PSLAxis Gamma where
  deck := g*a.deck*g⁻¹
  axis := fun t => (g : PSL2) • a.axis t
  isometry := (isometry_smul ℍ (g : PSL2)).comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    change ((g : PSL2)*(a.deck : PSL2)*(g : PSL2)⁻¹) • ((g : PSL2) • a.axis t)=_
    simp only [mul_smul,inv_smul_smul,a.translates]
  primitive b m hm he := by
    apply a.primitive ((MulAut.conj g).symm b) m hm
    apply (MulAut.conj g).injective
    change b^m=(MulAut.conj g) a.deck at he
    simpa only [map_pow,MulEquiv.apply_symm_apply] using he

def conjugateRoot (Gamma : SurfaceGroup) (g : Deck Gamma) {w : PSL2}
    (D : WordRootData Gamma w) : WordRootData Gamma ((g : PSL2)*w*(g : PSL2)⁻¹) where
  root := conjugateAxis Gamma g D.root
  multiplicity := D.multiplicity
  multiplicity_pos := D.multiplicity_pos
  power_eq := by
    change ((MulAut.conj (g : PSL2)) (D.root.deck : PSL2))^D.multiplicity=_
    rw [←map_pow,D.power_eq]
    rfl

/-- Closed-geodesic classes agree by the actual SAME-source deck conjugacy,
not merely by equality of their lengths or an arbitrary metric map. -/
theorem source_class_conjugate_axis (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S)
    (g : Deck (sourceGroup S h)) (a : PSLAxis (sourceGroup S h)) :
    C.classOf (axisToSource S hc h (conjugateAxis (sourceGroup S h) g a))=
      C.classOf (axisToSource S hc h a) := by
  symm
  apply (C.class_eq_iff _ _).mpr
  exact (conjugacy_transport S h a.deck (conjugateAxis (sourceGroup S h) g a).deck).mp
    ⟨g,Or.inl rfl⟩

end WP.V5.Local.SupportConjugation
