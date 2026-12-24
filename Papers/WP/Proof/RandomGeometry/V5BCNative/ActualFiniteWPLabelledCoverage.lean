import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledSourcePoint

/-! Pointwise reconstruction of the original ordered labelled geometry
supplies almost-everywhere coverage of the corresponding finite charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.FiniteForestGeometry

namespace WP.V5.Brownian.BC

universe u v w
variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u, v} Ψ}
  {H : WP.External.HyperbolicCurveGeometry.{u, v, w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

set_option maxHeartbeats 1400000 in
-- The two original cusp systems are compared through the dependent fixed finite realization.
/-- The same exact ordered finite code at two original WP source points
certifies equality of those points. -/
theorem actual_finite_wp_points_eq_of_shared_labelled_code
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (F : ClassicalFiniteGeometrySource)
    (X Y : G.Moduli 0 (N + 2) (fun _ => 0))
    (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N))
    (hX : ActualFiniteWPLabelledCodeGeometry W F X t p)
    (hY : ActualFiniteWPLabelledCodeGeometry W F Y t p) : X = Y := by
  let ΓX := B.group 0 (N + 2) hs X
  let ΓY := B.group 0 (N + 2) hs Y
  let S := F.realize t.val
  let Λ := actualGroup S.geometry.atlas S.geometry.holonomy
  obtain ⟨a,ha,hA⟩ := hX
  obtain ⟨b,hb,hB⟩ := hY
  change ΓX.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group at ha
  change ΓY.val.group.map (MulAut.conj b).toMonoidHom = Λ.val.group at hb
  let c := b⁻¹*a
  have hYInv (q : Deck Λ) : b⁻¹*(q : PSL2)*b ∈ ΓY.val.group := by
    have hq : (q : PSL2) ∈ ΓY.val.group.map (MulAut.conj b).toMonoidHom := by
      rw [hb]
      exact q.property
    obtain ⟨d,hd,hEq⟩ := hq
    have he : (MulAut.conj b) d = (q : PSL2) := hEq
    have hd' : b⁻¹*(q : PSL2)*b = d := by rw [←he,MulAut.conj_apply]; group
    rwa [hd']
  have hGX : ΓX.val.group.map (MulAut.conj c).toMonoidHom = ΓY.val.group := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : a*x*a⁻¹ ∈ Λ.val.group := ha ▸ ⟨x,hx,rfl⟩
      have ht := hYInv ⟨a*x*a⁻¹,hx'⟩
      change (MulAut.conj c) x ∈ ΓY.val.group
      simpa only [c,MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc] using ht
    · intro hz
      have hz' : b*z*b⁻¹ ∈ Λ.val.group := hb ▸ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,he⟩ := ha.symm ▸ hz'
      refine ⟨x,hx,?_⟩
      change (MulAut.conj a) x = b*z*b⁻¹ at he
      change (MulAut.conj c) x = z
      have hc' : (MulAut.conj c) x = b⁻¹*((MulAut.conj a) x)*b := by
        simp only [c,MulAut.conj_apply,mul_inv_rev,inv_inv]
        group
      rw [hc',he]
      group
  refine actual_wp_source_point_eq_of_labelled_conjugacy W X Y c hGX (fun j => ?_)
  obtain ⟨d,hd⟩ := hA j
  obtain ⟨e,he⟩ := hB j
  let f : Deck Λ := d*e⁻¹
  let q : Deck ΓY := ⟨b⁻¹*(f : PSL2)*b,hYInv f⟩
  refine ⟨q,?_⟩
  let P := ((W.sourceCusps X).peripheral.generator j : PSL2)
  let Q := ((W.sourceCusps Y).peripheral.generator j : PSL2)
  let r := (S.cusps.peripheral.generator
    (Fin.cast (congrArg (fun n => n+2) t.property.symm) (labelMap N p j)) : PSL2)
  change a*P*a⁻¹ = (d : PSL2)*r*(d : PSL2)⁻¹ at hd
  change b*Q*b⁻¹ = (e : PSL2)*r*(e : PSL2)⁻¹ at he
  have hP : P = a⁻¹*((d : PSL2)*r*(d : PSL2)⁻¹)*a := by rw [←hd]; group
  have hQ : Q = b⁻¹*((e : PSL2)*r*(e : PSL2)⁻¹)*b := by rw [←he]; group
  change c*P*c⁻¹ = (b⁻¹*((d : PSL2)*(e : PSL2)⁻¹)*b)*Q*
    (b⁻¹*((d : PSL2)*(e : PSL2)⁻¹)*b)⁻¹
  rw [hP,hQ]
  dsimp only [c]
  group

/-- All parametrizations of the complete original labelled finite code
family cover almost every original WP point, solely from the geometric
reconstruction and the original labelled marking quotient. -/
theorem actual_wp_ae_range_of_original_labelled_code_family
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 1 ≤ N)
    (f : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N} × Equiv.Perm (Fin N) →
      G.Moduli 0 (N + 2) (fun _ => 0))
    (hF : ∀ t p, ActualFiniteWPLabelledCodeGeometry W actualClassicalFiniteGeometrySource
      (f (t, p)) t p) :
    ∀ᵐ X ∂G.wpMeasure 0 (N + 2) (fun _ => 0), X ∈ range f := by
  filter_upwards [actual_wp_ae_has_original_labelled_finite_BC_code W hN] with X hX
  obtain ⟨t,p,hGeom⟩ := hX
  exact ⟨(t, p),(actual_finite_wp_points_eq_of_shared_labelled_code W
    actualClassicalFiniteGeometrySource X (f (t, p)) t p hGeom (hF t p)).symm⟩

end WP.V5.Brownian.BC
