import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.Selection

/-! A lawful actual AH on ANY fixed zero-pattern total moduli. The
pointwise source selection need not be measurable: group invariance makes
the resulting quotient function independent of that selection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.AllFaceOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

lemma conjugacy_transfer {K L Q R:Subgroup PSL2} (a b d:PSL2)
    (ha:K.map (MulAut.conj a).toMonoidHom=Q)
    (hb:L.map (MulAut.conj b).toMonoidHom=R)
    (hd:K.map (MulAut.conj d).toMonoidHom=L) :
    Q.map (MulAut.conj (b*d*a⁻¹)).toMonoidHom=R := by
  have hf:(MulAut.conj (b*d*a⁻¹)).toMonoidHom.comp (MulAut.conj a).toMonoidHom=
      (MulAut.conj b).toMonoidHom.comp (MulAut.conj d).toMonoidHom:=by
    apply MonoidHom.ext
    intro x
    change (b*d*a⁻¹)*(a*x*a⁻¹)*(b*d*a⁻¹)⁻¹=b*(d*x*d⁻¹)*b⁻¹
    group
  rw [←ha,Subgroup.map_map,hf,←Subgroup.map_map,hd,hb]

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
  (h a k:ℕ) (st:WP.Stable h (a+k)) (Z:Set (Fin (a+k)))
  (sigma:Equiv.Perm (Fin (a+k))) (hSort:∀i,sigma i∈Z↔i.val<a)
  (d:FaceSourceSelection W0 h a k st Z sigma)

/-- Actual source point, from the SAME selected raw marked homomorphism. -/
def selectedPoint
    (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z) :
    MarkedCarrierPoint W0 :=
  ⟨h,a,k,st,sortedSlots sigma t.val.1,sortedSlots_positive sigma hSort t.val.1,d.representation t⟩

variable (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

/-- Actual AH, not a postulated observable or bound. -/
def rawValue
    (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
    (f:ℝ→ℝ) (T:ℝ) : ℝ :=
  huangFillingOrbital ((selectedPoint W0 h a k st Z sigma hSort d t).surface Slices M) f T

include N in
/-- Full actual re-marking invariance is OWN, irrespective of the chosen
pointwise representatives and of the order of positive/cusp slots. -/
theorem rawValue_marking
    (t u:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
    (htu:TotalMarkingOrbit t u) (f:ℝ→ℝ) (T:ℝ) :
    rawValue W0 h a k st Z sigma hSort d Slices M t f T=
      rawValue W0 h a k st Z sigma hSort d Slices M u f T := by
  obtain ⟨alpha,_hAlpha,C,hConj⟩:=htu.2
  have hRaw:t.val.2.hom.range.map (MulAut.conj C⁻¹).toMonoidHom=u.val.2.hom.range:=
    TotalOrbital.remarking_range t.val.2 u.val.2 alpha C hConj
  have hGroup:=conjugacy_transfer (d.conjugator t) (d.conjugator u) C⁻¹
    (d.image_eq t) (d.image_eq u) hRaw
  obtain ⟨_e,_hMP,_hb,_hs,hAH⟩:=UnmarkedOrbital.actual_group_orbital_invariant W0 Slices M N
    (selectedPoint W0 h a k st Z sigma hSort d t)
    (selectedPoint W0 h a k st Z sigma hSort d u)
    (d.conjugator u*C⁻¹*(d.conjugator t)⁻¹) hGroup
  exact hAH f T

/-- The EXISTING full TotalModuli quotient, with its EXISTING Borel sigma.
Its function is obtained by OWN descent, not by a measurable selector. -/
def faceOrbital (f:ℝ→ℝ) (T:ℝ) :
    TotalModuli (W0.typeData h (a+k) st).referencePeripheral Z→ℝ :=
  Quot.lift (fun t=>rawValue W0 h a k st Z sigma hSort d Slices M t f T)
    (fun t u htu=>rawValue_marking W0 h a k st Z sigma hSort d Slices M N t u htu f T)

/-- Exact represented-point value on every fibre, with no a.e. exception. -/
theorem faceOrbital_rep
    (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
    (f:ℝ→ℝ) (T:ℝ) :
    faceOrbital W0 h a k st Z sigma hSort d Slices M N f T (Quot.mk _ t)=
      rawValue W0 h a k st Z sigma hSort d Slices M t f T := rfl

/-- Literal original-group identification, for ANY actual source point of
that same group (not merely the point used to construct the function). -/
theorem faceOrbital_group_value
    (t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
    (p:MarkedCarrierPoint W0) (C:PSL2)
    (hp:t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
      (markedImage p.representation).val.group)
    (f:ℝ→ℝ) (T:ℝ) :
    faceOrbital W0 h a k st Z sigma hSort d Slices M N f T (Quot.mk _ t)=
      huangFillingOrbital (p.surface Slices M) f T := by
  have hid:t.val.2.hom.range.map (MulAut.conj (1:PSL2)).toMonoidHom=t.val.2.hom.range:=by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,hxz⟩:=Subgroup.mem_map.mp hz
      have he:x=z:=by
        change (1:PSL2)*x*1⁻¹=z at hxz
        simpa using hxz
      exact he ▸ hx
    · intro hz
      exact Subgroup.mem_map.mpr ⟨z,hz,by change (1:PSL2)*z*1⁻¹=z;simp⟩
  have hGroup:=conjugacy_transfer (d.conjugator t) C 1 (d.image_eq t) hp hid
  obtain ⟨_e,_hMP,_hb,_hs,hAH⟩:=UnmarkedOrbital.actual_group_orbital_invariant W0 Slices M N
    (selectedPoint W0 h a k st Z sigma hSort d t) p
    (C*1*(d.conjugator t)⁻¹) hGroup
  exact hAH f T

/-- Independence of EVERY pointwise source selection. No measurable choice
condition is added to either selection. -/
theorem faceOrbital_selection_independent
    (d':FaceSourceSelection W0 h a k st Z sigma) (f:ℝ→ℝ) (T:ℝ) :
    faceOrbital W0 h a k st Z sigma hSort d Slices M N f T=
      faceOrbital W0 h a k st Z sigma hSort d' Slices M N f T := by
  funext q
  refine Quot.inductionOn q (fun t=>?_) 
  exact faceOrbital_group_value W0 h a k st Z sigma hSort d Slices M N t
    (selectedPoint W0 h a k st Z sigma hSort d' t) (d'.conjugator t) (d'.image_eq t) f T

end WP.V5.AllFaceOrbital
