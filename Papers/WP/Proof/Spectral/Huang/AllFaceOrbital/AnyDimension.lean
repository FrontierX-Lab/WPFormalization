import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.Source

/-! OWN application on the ORIGINAL n-labelled reference, without asking a
consumer to replace n by a cusp/slot sum or to assume an observable decoder.
The finite sorting and pointwise source data are constructed inside proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.AllFaceOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- A fixed arbitrary zero pattern with at least one positive boundary has
ONE actual joint orbital family before ALL tests. Every raw original group
has a genuine same-group source point, and the value is fixed by ANY such
point. No measurable source selector or dimension-cast interface is a premise. -/
theorem exists_actual_joint_orbital_family
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (h n:ℕ) (st:WP.Stable h n) (Z:Set (Fin n)) (hPos:∃i,i∉Z) :
    ∃F:(ℝ→ℝ)→ℝ→TotalModuli (W0.typeData h n st).referencePeripheral Z→ℝ,
      (∀t:TotalRepresentation (W0.typeData h n st).referencePeripheral Z,
        ∃(p:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage p.representation).val.group) ∧
      (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F f T)) ∧
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (W0.typeData h n st).referencePeripheral Z)
        (p:MarkedCarrierPoint W0) (C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage p.representation).val.group →
        F f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T := by
  obtain ⟨a,ha⟩:∃a:ℕ,Fintype.card Z=a:=⟨_,rfl⟩
  obtain ⟨k,hk⟩:∃k:ℕ,Fintype.card (Zᶜ:Set (Fin n))=k:=⟨_,rfl⟩
  have hsum:a+k=n:=by
    have he:=Fintype.card_congr (Equiv.Set.sumCompl Z)
    simpa only [Fintype.card_sum,Fintype.card_fin,ha,hk] using he
  have hnk:n=a+k:=hsum.symm
  subst n
  have hkpos:1≤k:=by
    obtain ⟨i,hi⟩:=hPos
    have hp:0<Fintype.card (Zᶜ:Set (Fin (a+k))):=
      Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    omega
  let ec:Fin a≃Z:=Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using ha.symm)
  let ep:Fin k≃(Zᶜ:Set (Fin (a+k))):=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hk.symm)
  let sigma:Equiv.Perm (Fin (a+k)):=finSumFinEquiv.symm.trans
    ((Equiv.sumCongr ec ep).trans (Equiv.Set.sumCompl Z))
  have hSort:∀i,sigma i∈Z↔i.val<a:=by
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · have he:sigma (Fin.castAdd k j)=(ec j).val:=by simp [sigma]
      rw [he]
      exact iff_of_true (ec j).property j.isLt
    · have he:sigma (Fin.natAdd a j)=(ep j).val:=by simp [sigma]
      rw [he]
      exact iff_of_false (ep j).property (by change ¬a+j.val<a;omega)
  obtain ⟨d,hD⟩:=exists_actual_joint_orbital_source W0 Slices M N h a k st hkpos Z sigma hSort
  let F (f:ℝ→ℝ) (T:ℝ):TotalModuli (W0.typeData h (a+k) st).referencePeripheral Z→ℝ:=
    faceOrbital W0 h a k st Z sigma hSort d Slices M N f T
  refine ⟨F,?_,?_,?_⟩
  · intro t
    exact ⟨selectedPoint W0 h a k st Z sigma hSort d t,d.conjugator t,d.image_eq t⟩
  · intro f T B hf
    exact (hD f T B hf).1
  · intro f T t p C hp
    exact faceOrbital_group_value W0 h a k st Z sigma hSort d Slices M N t p C hp f T

end WP.V5.AllFaceOrbital
