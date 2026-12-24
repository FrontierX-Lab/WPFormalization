import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPChartStabilizer
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! The exact physical encoding is unique even when the nonroot labels
are permuted. This eliminates overlap between genuinely different cells
of the full labelled WP atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC

private theorem labelMap_eq_of_permutation (N : ℕ) (p q : Equiv.Perm (Fin N))
    (h : ∀ j, labelMap N p j = labelMap N q j) : p = q := by
  ext k
  let j : Fin (N + 2) := ⟨k.val + 1, by have := k.isLt; omega⟩
  have h₀ : j.val ≠ 0 := by simp [j]
  have h₁ : j.val ≠ N + 1 := by dsimp [j]; have := k.isLt; omega
  have hJ : (⟨j.val-1, by have := k.isLt; dsimp [j]; omega⟩ : Fin N) = k := by
    apply Fin.ext
    simp [j]
  have he := congrArg Fin.val (h j)
  simp only [labelMap,h₀,h₁,dite_false,hJ] at he
  exact Nat.add_right_cancel he

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

open Common

/-- The exact labelled geometric match used in the finite WP dictionary,
at a strict tree of the prescribed size. -/
def ActualFiniteWPLabelledCodeGeometry (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (F : ClassicalFiniteGeometrySource) (X : G.Moduli 0 (N + 2) (fun _ => 0))
    (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)) : Prop :=
  let Γ := B.group 0 (N + 2) hs X
  let S := F.realize t.val
  let Δ := actualGroup S.geometry.atlas S.geometry.holonomy
  ∃ a : PSL2, Γ.val.group.map (MulAut.conj a).toMonoidHom = Δ.val.group ∧
    ∀ j : Fin (N + 2), ∃ b : Deck Δ,
      a * ((W.sourceCusps X).peripheral.generator j : PSL2) * a⁻¹ =
        (b : PSL2) * (S.cusps.peripheral.generator
          (Fin.cast (congrArg (fun n => n + 2) t.property.symm) (labelMap N p j)) : PSL2) *
          (b : PSL2)⁻¹

set_option maxHeartbeats 1200000 in
-- Each conjugacy is aligned at both actual distinguished cusp classes.
/-- A WP point cannot have two distinct strict finite labelled codes.
The geometric tree is recovered from its two distinguished cusps,
and the physical deck normalizer then determines all other labels. -/
theorem actual_finite_wp_labelled_code_unique (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (F : ClassicalFiniteGeometrySource) (X : G.Moduli 0 (N + 2) (fun _ => 0)) (hN : 2 ≤ N)
    {t s : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}} {p q : Equiv.Perm (Fin N)}
    (hT : ActualFiniteWPLabelledCodeGeometry W F X t p)
    (hS : ActualFiniteWPLabelledCodeGeometry W F X s q) : t = s ∧ p = q := by
  let Γ := B.group 0 (N + 2) hs X
  let C := W.sourceCusps X
  let o := Fin.last (N + 1)
  have hO (u : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (r : Equiv.Perm (Fin N)) :
      Fin.cast (congrArg (fun n => n + 2) u.property.symm) (labelMap N r o) =
        Fin.last (u.val.val.1.numLeaves + 1) := by
    apply Fin.ext
    simp [labelMap,o]
    omega
  have hR (u : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (r : Equiv.Perm (Fin N)) :
      Fin.cast (congrArg (fun n => n + 2) u.property.symm) (labelMap N r 0) = 0 := by
    apply Fin.ext
    simp [labelMap]
  obtain ⟨a,ha,hA⟩ := hT
  obtain ⟨b,hb,hB⟩ := hS
  have hT₀ := hA 0
  have hT₁ := hA o
  have hS₀ := hB 0
  have hS₁ := hB o
  rw [hO] at hT₁ hS₁
  rw [hR] at hT₀ hS₀
  have he : t = s := Subtype.ext
    (actual_finite_tree_eq_of_shared_marked_psl_surface t.val s.val (F.realize t.val)
      (F.realize s.val) (t.property.symm ▸ hN) (s.property.symm ▸ hN) Γ
      (C.peripheral.generator o) (C.peripheral.generator 0) a b ha hb hT₁ hS₁ hT₀ hS₀)
  subst s
  refine ⟨rfl,labelMap_eq_of_permutation N p q (fun j => ?_)⟩
  let R := F.realize t.val
  let Δ := actualGroup R.geometry.atlas R.geometry.holonomy
  let u := b * a⁻¹
  have hBack : Δ.val.group.map (MulAut.conj a⁻¹).toMonoidHom = Γ.val.group := by
    rw [←ha,WP.V5.IntrinsicLift.map_conj_comp,inv_mul_cancel]
    have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
      ext x
      change 1 * x * (1 : PSL2)⁻¹ = x
      simp
    rw [hId,Subgroup.map_id]
  have hGroup : Δ.val.group.map (MulAut.conj u).toMonoidHom = Δ.val.group := by
    rw [show u = b * a⁻¹ from rfl,←WP.V5.IntrinsicLift.map_conj_comp,hBack,hb]
  let orig := R.cusps.peripheral.generator (Fin.last (t.val.val.1.numLeaves + 1))
  let root := R.cusps.peripheral.generator 0
  have hOrig := actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup
    (C.peripheral.generator o) orig orig hT₁ hS₁
  have hRoot := actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup
    (C.peripheral.generator 0) root root hT₀ hS₀
  have hU := actual_finite_marked_psl_normalizer_mem_deck t.val R (t.property.symm ▸ hN) u hGroup
    hOrig hRoot
  let v : Deck Δ := ⟨u,hU⟩
  let i := Fin.cast (congrArg (fun n => n + 2) t.property.symm) (labelMap N p j)
  let k := Fin.cast (congrArg (fun n => n + 2) t.property.symm) (labelMap N q j)
  obtain ⟨d,hd⟩ := actual_marked_peripheral_conjugacy_of_shared_psl_surface hGroup
    (C.peripheral.generator j) (R.cusps.peripheral.generator i) (R.cusps.peripheral.generator k)
    (hA j) (hB j)
  have hEq : i = k := by
    by_contra hne
    apply R.cusps.peripheral.distinct i k hne
    refine ⟨d⁻¹ * v,Or.inl (Subtype.ext ?_)⟩
    change (R.cusps.peripheral.generator k : PSL2) =
      ((d : PSL2)⁻¹ * u) * (R.cusps.peripheral.generator i : PSL2) * ((d : PSL2)⁻¹ * u)⁻¹
    calc
      _ = (d : PSL2)⁻¹ * (u * (R.cusps.peripheral.generator i : PSL2) * u⁻¹) *
          (d : PSL2) := by rw [hd]; group
      _ = _ := by group
  exact (Fin.cast_injective _ hEq)

end WP.V5.Brownian.BC
