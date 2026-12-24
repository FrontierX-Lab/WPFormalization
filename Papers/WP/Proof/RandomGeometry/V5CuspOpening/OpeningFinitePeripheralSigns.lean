import Papers.WP.Proof.Local.CoreMarking.Ends
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy
import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent
import Papers.WP.Proof.Local.DecoratedCut.Relabelling

/-! The unsigned comparisons in a genuine physical cut preserve each label.
Any remaining ambiguity has a finite sign vector on the same peripheral
loops. An isotopy of the actual plane markings supplies the reference
automorphism. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

open Set Topology Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Spectral.ConjugateExponentProof
open WP.V5.DecoratedCutCandidate (PeripheralDeckConjugate)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

def peripheralWithSign {G : Type*} [Group G] (p : G) (s : Bool) : G :=
  if s then p⁻¹ else p

@[simp] theorem peripheral_false {G : Type*} [Group G] (p : G) : peripheralWithSign p false = p := rfl
@[simp] theorem peripheral_true {G : Type*} [Group G] (p : G) : peripheralWithSign p true = p⁻¹ := rfl

private theorem peripheral_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) (p : G) (s : Bool) :
    f (peripheralWithSign p s) = peripheralWithSign (f p) s := by
  cases s <;> simp

private theorem peripheral_conj {G : Type*} [Group G] (p b : G) (s : Bool) :
    peripheralWithSign (b*p*b⁻¹) s = b*peripheralWithSign p s*b⁻¹ := by
  exact (peripheral_map (MulAut.conj b).toMonoidHom p s).symm

private theorem peripheral_sign_trans {G : Type*} [Group G] (p : G) (s t : Bool) :
    peripheralWithSign (peripheralWithSign p s) t = peripheralWithSign p (s ^^ t) := by
  cases s <;> cases t <;> simp

/-- A reference homeomorphism with its actual finite peripheral signs. -/
def PhysicalPeripheralSigns (a : MulAut (Deck R.val)) (s : Fin n → Bool) : Prop :=
  (∃ f : ℍ ≃ₜ ℍ, IsotopicToIdentity f ∧
    ∀ (b : Deck R.val) (z : ℍ), f ((b:PSL2) • z) = (a b : PSL2) • f z) ∧
  ∀ j, ∃ w : Deck R.val, a (P.generator j) = w*peripheralWithSign (P.generator j) (s j)*w⁻¹

theorem opening_isotopy_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) :
    IsotopicToIdentity (f.trans g) := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := hg
  refine ⟨(fun t => (F t).trans (G t)),?_,?_,hG.comp (continuous_fst.prodMk hF),
    hFi.comp (continuous_fst.prodMk hGi)⟩
  · change (F ⟨0,by norm_num⟩).trans (G ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀,hG₀]
    rfl
  · change (F ⟨1,by norm_num⟩).trans (G ⟨1,by norm_num⟩) = f.trans g
    rw [hF₁,hG₁]

private theorem opening_isotopy_symm {f : ℍ ≃ₜ ℍ} (hf : IsotopicToIdentity f) :
    IsotopicToIdentity f.symm := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  exact ⟨fun t => (F t).symm,congrArg Homeomorph.symm hF₀,congrArg Homeomorph.symm hF₁,hFi,hF⟩

theorem physical_peripheral_signs_one :
    PhysicalPeripheralSigns P (1 : MulAut (Deck R.val)) (fun _ => false) := by
  refine ⟨⟨Homeomorph.refl _,isotopicToIdentity_refl,fun _ _ => rfl⟩,?_⟩
  intro j
  exact ⟨1,by simp⟩

theorem physical_peripheral_signs_mul {a b : MulAut (Deck R.val)} {s t : Fin n → Bool}
    (ha : PhysicalPeripheralSigns P a s) (hb : PhysicalPeripheralSigns P b t) :
    PhysicalPeripheralSigns P (a*b) (fun j => s j ^^ t j) := by
  obtain ⟨⟨f,hf,hfEq⟩,ha⟩ := ha
  obtain ⟨⟨g,hg,hgEq⟩,hb⟩ := hb
  refine ⟨⟨g.trans f,opening_isotopy_trans hg hf,?_⟩,?_⟩
  · intro w z
    change f (g ((w:PSL2) • z)) = (a (b w) : PSL2) • f (g z)
    rw [hgEq,hfEq]
  · intro j
    obtain ⟨u,hu⟩ := ha j
    obtain ⟨v,hv⟩ := hb j
    refine ⟨a v*u,?_⟩
    change a (b (P.generator j)) = _
    rw [hv,map_mul,map_mul,map_inv]
    change a v * a.toMonoidHom (peripheralWithSign (P.generator j) (t j)) * (a v)⁻¹ = _
    rw [peripheral_map]
    change a v * peripheralWithSign (a (P.generator j)) (t j) * (a v)⁻¹ = _
    rw [hu,peripheral_conj,peripheral_sign_trans]
    group

theorem physical_peripheral_signs_inv {a : MulAut (Deck R.val)} {s : Fin n → Bool}
    (ha : PhysicalPeripheralSigns P a s) :
    PhysicalPeripheralSigns P a⁻¹ s := by
  obtain ⟨⟨f,hf,hEq⟩,ha⟩ := ha
  refine ⟨⟨f.symm,opening_isotopy_symm hf,?_⟩,?_⟩
  · intro w z
    apply f.injective
    rw [f.apply_symm_apply,hEq,f.apply_symm_apply]
    exact congrArg (fun γ : Deck R.val => (γ : PSL2) • z) (a.apply_symm_apply w).symm
  · intro j
    obtain ⟨u,hu⟩ := ha j
    refine ⟨(a.symm u)⁻¹,?_⟩
    apply a.injective
    change a (a.symm (P.generator j)) =
      a ((a.symm u)⁻¹*peripheralWithSign (P.generator j) (s j)*((a.symm u)⁻¹)⁻¹)
    simp only [map_mul,map_inv,MulEquiv.apply_symm_apply,inv_inv]
    change P.generator j = u⁻¹ * a.toMonoidHom (peripheralWithSign (P.generator j) (s j)) * u
    rw [peripheral_map]
    change P.generator j = u⁻¹ * peripheralWithSign (a (P.generator j)) (s j) * u
    rw [hu,peripheral_conj,peripheral_sign_trans,Bool.xor_self,peripheral_false]
    group

theorem physical_peripheral_signs_pos_iff {a : MulAut (Deck R.val)} :
    PhysicalPeripheralSigns P a (fun _ => false) ↔ GeometricMarkingChange P a := by
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by simpa only [PreservesPeripheralLabels,peripheral_false] using h2,h1⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h2,by simpa only [PreservesPeripheralLabels,peripheral_false] using h1⟩

/-- A physically equivalent labelled pair differs by a reference
reparametrization with finite peripheral signs and the same ambient
PSL conjugacy. -/
theorem exists_reference_peripheral_signs_of_physical_conjugacy {L : Fin n → ℝ}
    (ρ σ : MarkedRepresentation P L) (q : PSL2)
    (hG : (markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = (markedImage σ).val.group)
    (hP : ∀ j, PeripheralDeckConjugate (markedImage σ)
      (q*ρ.val.hom (P.generator j)*q⁻¹) (σ.val.hom (P.generator j))) :
    ∃ (s : Fin n → Bool) (a : MulAut (Deck R.val)), PhysicalPeripheralSigns P a s ∧
      ∀ b, σ.val.hom (a b) = q*ρ.val.hom b*q⁻¹ := by
  let ρE : Deck R.val ≃* Deck (markedImage ρ) := MonoidHom.ofInjective ρ.property.faithful
  let σE : Deck R.val ≃* Deck (markedImage σ) := MonoidHom.ofInjective σ.property.faithful
  let qE := conjugateDeckEquiv (markedImage ρ) (markedImage σ) q hG
  let a : MulAut (Deck R.val) := (ρE.trans qE).trans σE.symm
  have hA (b : Deck R.val) : σ.val.hom (a b) = q*ρ.val.hom b*q⁻¹ := by
    change (σE (σE.symm (qE (ρE b))) : PSL2) = _
    rw [σE.apply_symm_apply,conjugateDeckEquiv_coe]
    rfl
  have hSign (j : Fin n) : ∃ ε : Bool, ∃ w : Deck R.val,
      a (P.generator j) = w*peripheralWithSign (P.generator j) ε*w⁻¹ := by
    obtain ⟨k,hk | hk⟩ := hP j
    · refine ⟨false,σE.symm k,σ.property.faithful ?_⟩
      rw [hA,peripheral_false,map_mul,map_mul,map_inv,hk]
      change _ = (σE (σE.symm k):PSL2)*_*(σE (σE.symm k):PSL2)⁻¹
      rw [σE.apply_symm_apply]
    · refine ⟨true,σE.symm k,σ.property.faithful ?_⟩
      rw [hA,peripheral_true,map_mul,map_mul,map_inv,map_inv,hk]
      change _ = (σE (σE.symm k):PSL2)*_*(σE (σE.symm k):PSL2)⁻¹
      rw [σE.apply_symm_apply]
  choose s k hk using hSign
  obtain ⟨f,hf,hfEq⟩ := ρ.property.marking
  obtain ⟨g,hg,hgEq⟩ := σ.property.marking
  let b := Homeomorph.smul (α := ℍ) q
  refine ⟨s,a,⟨⟨(f.trans b).trans g.symm,
    opening_isotopy_trans (opening_isotopy_trans hf (psl_smul_isotopicToIdentity q))
      (opening_isotopy_symm hg),?_⟩,fun i => ⟨k i,hk i⟩⟩,hA⟩
  intro w z
  apply g.injective
  change g (g.symm (q • f ((w:PSL2) • z))) =
    g ((a w : PSL2) • g.symm (q • f z))
  rw [g.apply_symm_apply,hfEq,hgEq,g.apply_symm_apply,hA]
  simp only [mul_smul,inv_smul_smul]

end WP.V5.CuspOpening
