import Papers.WP.Proof.Local.CyclicTupleUnfolding.SimpleAdapter
import Papers.WP.Proof.Local.WeilPetersson.PeripheralData

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.RootClosed WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma primitive_trace_two_parabolic {p : PSL2} (hp : p≠1) (A : SL(2,ℝ))
    (hA : (QuotientGroup.mk A : PSL2)=p) (ht : |Matrix.trace A.val|=2) : IsParabolicPSL p := by
  refine ⟨A,hA,?_,?_⟩
  · rintro ⟨r,hr⟩
    have hd := congrArg Matrix.det hr
    rw [A.property] at hd
    have hr2 : r^2=1 := by simpa [Matrix.det_fin_two,Matrix.scalar] using hd
    have hc : A∈Subgroup.center SL(2,ℝ) := Matrix.SpecialLinearGroup.mem_center_iff.mpr
      ⟨r,by simpa using hr2,hr⟩
    exact hp (hA.symm.trans ((QuotientGroup.eq_one_iff A).mpr hc))
  · rw [Matrix.discr_fin_two,A.property]
    have hsq := congrArg (fun x : ℝ => x^2) ht
    rw [sq_abs] at hsq
    nlinarith

lemma matrix_parabolic_abs_trace (A : SL(2,ℝ)) (hA : A.val.IsParabolic) :
    |Matrix.trace A.val|=2 := by
  have hd := hA.2
  rw [Matrix.discr_fin_two,A.property] at hd
  rcases le_total 0 (Matrix.trace A.val) with ht | ht
  · rw [abs_of_nonneg ht]
    nlinarith
  · rw [abs_of_nonpos ht]
    nlinarith

lemma peripheral_native_primitive (Gamma : SurfaceGroup) {n : ℕ} (P : PeripheralSystem Gamma n)
    (i : Fin n) : NativePrimitive Gamma (P.generator i) := P.primitive i

variable (B : BorderedGeometry.{u,v}) (h : DeckRegularity B.surface)

lemma peripheral_generator_support {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) (i : Fin n) :
    ParabolicSupport B h (Subgroup.zpowers (P.generator i : PSL2)) := by
  obtain ⟨A,hA,ht⟩ := P.parabolic i
  exact ⟨(P.generator i : PSL2),(native_primitive_iff_psl _ _).mp (peripheral_native_primitive _ P i),
    rfl,A,hA,matrix_parabolic_abs_trace A ht⟩

/-- A literal primitive parabolic generator belongs to one of the SAME
actual source's complete peripheral conjugacy classes, up to orientation. -/
theorem parabolicTuple_mem_iff_peripheral_orbit {n : ℕ}
    (P : PeripheralSystem (sourceGroup B.surface h) n) (j : ℕ)
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) :
    a∈parabolicTupleSubset B h j ↔ ∃ i : Fin n,
      a∈cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j := by
  constructor
  · rintro ⟨p,hp,hH,A,hA,ht⟩
    let pD : Deck (sourceGroup B.surface h) := ⟨p,hp.1⟩
    have hpar := primitive_trace_two_parabolic hp.2.1 A hA ht
    obtain ⟨i,g,k,_hk,hpow⟩ := (P.complete pD).mp hpar
    let d : Deck (sourceGroup B.surface h) := g*P.generator i*g⁻¹
    have hd : pD=d^k := hpow.trans (map_zpow (MulAut.conj g).toMonoidHom (P.generator i) k)
    have hm : p∈Subgroup.zpowers (d : PSL2) :=
      Subgroup.mem_zpowers_iff.mpr ⟨k,congrArg (fun x : Deck (sourceGroup B.surface h) => (x : PSL2)) hd.symm⟩
    have he := WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ d.property hp hm
    refine ⟨i,g,?_⟩
    rw [hH,cyclic_conjugate_group]
    change Subgroup.zpowers p=Subgroup.zpowers (d : PSL2)
    rcases he with he | he
    · rw [he]
    · rw [he,Subgroup.zpowers_inv]
  · rintro ⟨i,g,hg⟩
    have hp := parabolicSupport_map_conjugate B h (Subgroup.zpowers (P.generator i : PSL2)) g
      (peripheral_generator_support B h P i)
    rw [MonoidHom.map_zpowers] at hp
    change ParabolicSupport B h _
    rw [hg,cyclic_conjugate_group]
    exact hp

/-- Distinct actual peripheral labels cannot label the SAME generated
primitive cyclic group. Inverse generators remain the same cusp label. -/
theorem peripheral_orbit_tuple_unique {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n)
    (j : ℕ) (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (i m : Fin n)
    (hi : a∈cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
    (hm : a∈cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator m) j) : i=m := by
  obtain ⟨g,hg⟩ := hi
  obtain ⟨k,hk⟩ := hm
  rw [cyclic_conjugate_group] at hg hk
  let ci := g*P.generator i*g⁻¹
  let cm := k*P.generator m*k⁻¹
  have he : Subgroup.zpowers (ci : PSL2)=Subgroup.zpowers (cm : PSL2) := hg.symm.trans hk
  have hci : NativePrimitive (sourceGroup B.surface h) ci :=
    primitive_map (MulAut.conj g) (P.generator i) (peripheral_native_primitive _ P i)
  have hmem : (ci : PSL2)∈Subgroup.zpowers (cm : PSL2) := he ▸ Subgroup.mem_zpowers _
  have hp := WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ cm.property
    ((native_primitive_iff_psl _ _).mp hci) hmem
  by_contra hne
  apply P.distinct i m hne
  refine ⟨k⁻¹*g,?_⟩
  rcases hp with hp | hp
  · have hcm : cm=ci := (Subtype.ext hp).symm
    left
    calc
      P.generator m=k⁻¹*cm*k := by dsimp [cm];group
      _=k⁻¹*ci*k := congrArg (fun x => k⁻¹*x*k) hcm
      _=(k⁻¹*g)*P.generator i*(k⁻¹*g)⁻¹ := by dsimp [ci];group
  · have hcm : cm=ci⁻¹ := by
      have hx : ci=cm⁻¹ := Subtype.ext hp
      rw [hx,inv_inv]
    right
    calc
      P.generator m=k⁻¹*cm*k := by dsimp [cm];group
      _=k⁻¹*ci⁻¹*k := congrArg (fun x => k⁻¹*x*k) hcm
      _=(k⁻¹*g)*(P.generator i)⁻¹*(k⁻¹*g)⁻¹ := by dsimp [ci];group

end WP.V5.Stage1.CyclicUnfold
