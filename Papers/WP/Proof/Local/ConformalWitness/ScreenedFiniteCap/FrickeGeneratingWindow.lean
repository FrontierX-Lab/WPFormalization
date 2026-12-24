import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenBorel
import Papers.WP.Proof.Local.FullWindowSupport.Realizable
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting

/-! Compactness in the actual Fricke quotient gives a common generating
displacement radius at a point on each represented surface. This is a
compactness statement on the same geometric holonomies as the cap screen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.ActualCutFibres
open WP.V5.Local.WindowGroup WP.V5.Local.Factorial WP.V5.Local.TupleIntegral WP.V5.Local.WindowSupport
open WP.V5.Local.AreaRootedClasses WP.V5.Local.BallBorel

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) {m : ℕ}

private def shortFrickeGenerators (N : ℕ) (ρ : TotalRepresentation S Z) : Prop :=
  ∃ (x : ℍ) (b : Fin m → Deck R.val),
    Subgroup.closure (range b) = ⊤ ∧ ∀ i, dist x (ρ.val.2.hom (b i) • x) < N

private theorem range_closure_auto (a : MulAut (Deck R.val))
    (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤) :
    Subgroup.closure (range (fun i => a (b i))) = ⊤ := by
  change Subgroup.closure (range (a.toMonoidHom ∘ b)) = ⊤
  rw [range_comp, ← MonoidHom.map_closure, hb]
  apply top_unique
  intro z _
  exact ⟨a.symm z,Subgroup.mem_top _,a.apply_symm_apply _⟩

include S Z in
private theorem shortFrickeGenerators_congr (N : ℕ) {ρ η : TotalRepresentation S Z}
    (h : TotalMarkingOrbit ρ η) :
    shortFrickeGenerators S Z (m := m) N ρ ↔ shortFrickeGenerators S Z (m := m) N η := by
  obtain ⟨_,a,_,c,hc⟩ := h
  constructor
  · rintro ⟨x,b,hb,hB⟩
    refine ⟨c⁻¹ • x,fun i => a.symm (b i),range_closure_auto a.symm b hb,fun i => ?_⟩
    rw [hc (a.symm (b i)), a.apply_symm_apply]
    rw [mul_smul,mul_smul,smul_inv_smul,(isometry_smul ℍ c⁻¹).dist_eq]
    exact hB i
  · rintro ⟨x,b,hb,hB⟩
    refine ⟨c • x,fun i => a (b i),range_closure_auto a b hb,fun i => ?_⟩
    have he : ρ.val.2.hom (a (b i)) = c * η.val.2.hom (b i) * c⁻¹ := by
      rw [hc (b i)]
      group
    rw [he,mul_smul,mul_smul,inv_smul_smul,(isometry_smul ℍ c).dist_eq]
    exact hB i

private def frickeGeneratingWindowSet (N : ℕ) : Set (TotalModuli S Z) :=
  Quot.lift (shortFrickeGenerators S Z (m := m) N)
    (fun _ _ h => propext (shortFrickeGenerators_congr S Z N h))

private theorem isOpen_frickeGeneratingWindowSet (N : ℕ) :
    IsOpen (frickeGeneratingWindowSet S Z (m := m) N) := by
  change IsOpen (Quot.lift _ _ : Quot (@TotalMarkingOrbit R n S Z) → Prop)
  apply isOpen_coinduced.mpr
  change IsOpen {ρ | shortFrickeGenerators S Z (m := m) N ρ}
  let B := {b : Fin m → Deck R.val // Subgroup.closure (range b) = ⊤}
  have hEq : {ρ | shortFrickeGenerators S Z (m := m) N ρ} =
      ⋃ (x : ℍ) (b : B), ⋂ i,
        {ρ | dist x (ρ.val.2.hom (b.val i) • x) < (N : ℝ)} := by
    ext ρ
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, shortFrickeGenerators]
    exact ⟨fun ⟨x,b,hb,h⟩ => ⟨x,⟨b,hb⟩,h⟩,fun ⟨x,b,h⟩ => ⟨x,b.val,b.property,h⟩⟩
  rw [hEq]
  apply isOpen_iUnion
  intro x
  apply isOpen_iUnion
  intro b
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (continuous_const.dist
    ((continuous_total_holonomy_eval S Z (b.val i)).smul continuous_const)) continuous_const

/-- Every compact screen in the actual unmarked Fricke topology has one
integer bound on a finite generating tuple at some base point of each
literal image group in the screen. -/
theorem compact_fricke_screen_generating_window (b : Fin m → Deck R.val)
    (hb : Subgroup.closure (range b) = ⊤)
    (σ : Set (TotalModuli S Z)) (hσ : IsCompact σ) :
    ∃ N : ℕ, ∀ Γ : SurfaceGroup, groupInFrickeScreen S Z σ Γ →
      ∃ x : ℍ, Subgroup.closure
        {a : PSL2 | a ∈ Γ.val.group ∧ dist x (a • x) ≤ (N : ℝ)} = Γ.val.group := by
  classical
  let U := frickeGeneratingWindowSet S Z (m := m)
  have hCover : σ ⊆ ⋃ N : ℕ, U N := by
    intro q _
    induction q using Quot.inductionOn with
    | _ ρ =>
      let x := UpperHalfPlane.I
      let f (i : Fin m) := dist x (ρ.val.2.hom (b i) • x)
      obtain ⟨N,hN⟩ := exists_nat_gt (∑ i, f i)
      refine mem_iUnion.mpr ⟨N, x, b, hb, fun i => ?_⟩
      exact (Finset.single_le_sum (fun j _ => dist_nonneg : ∀ j ∈ Finset.univ, 0 ≤ f j)
        (Finset.mem_univ i)).trans_lt hN
  obtain ⟨T,hT⟩ := hσ.elim_finite_subcover U
    (isOpen_frickeGeneratingWindowSet S Z (m := m)) hCover
  refine ⟨T.sup id,?_⟩
  intro Γ hΓ
  obtain ⟨ρ,hρ,hEq⟩ := hΓ
  obtain ⟨N,hN,x,b',hb',hB⟩ := mem_iUnion₂.mp (hT hρ)
  have hN' : (N : ℝ) ≤ (T.sup id : ℕ) := by
    exact_mod_cast (show id N ≤ T.sup id from Finset.le_sup hN)
  refine ⟨x,le_antisymm ((Subgroup.closure_le Γ.val.group).mpr fun a ha => ha.1) ?_⟩
  have hG : ρ.val.2.hom.range = Γ.val.group := congrArg SubgroupState.group hEq
  have hGen : Subgroup.closure (ρ.val.2.hom '' range b') = Γ.val.group := by
    rw [← MonoidHom.map_closure, hb', Subgroup.map_top, hG]
  calc
    Γ.val.group = Subgroup.closure (ρ.val.2.hom '' range b') := hGen.symm
    _ ≤ _ := by
      apply Subgroup.closure_mono
      rintro a ⟨_,⟨i,rfl⟩,rfl⟩
      refine ⟨?_,(hB i).le.trans hN'⟩
      rw [← hG]
      exact ⟨b' i,rfl⟩

/-- For an actual Fricke compact screen the integer radius can be used
directly by the existing full displacement window, after changing frame
on each very same surface. -/
theorem compact_fricke_screen_generated_fullWindow (b : Fin m → Deck R.val)
    (hb : Subgroup.closure (range b) = ⊤)
    (σ : Set (TotalModuli S Z)) (hσ : IsCompact σ) :
    ∃ N : ℕ, ∀ Γ : SurfaceGroup, groupInFrickeScreen S Z σ Γ →
      ∃ g : PSL2, generatedGroup (actualFullWindow (reframedSurface Γ g) N) =
        (reframedSurface Γ g).val.group := by
  obtain ⟨N,hN⟩ := compact_fricke_screen_generating_window S Z b hb σ hσ
  refine ⟨N,?_⟩
  intro Γ hΓ
  obtain ⟨x,hx⟩ := hN Γ hΓ
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq PSL2 UpperHalfPlane.I x
  refine ⟨g,?_⟩
  let C := MulAut.conj g⁻¹
  let Δ := reframedSurface Γ g
  let A := {a : PSL2 | a ∈ Γ.val.group ∧ dist x (a • x) ≤ (N : ℝ)}
  have hC : Γ.val.group.map C.toMonoidHom = Δ.val.group := reframed_group_map Γ g
  have hDisp (a : PSL2) : displacement (C a) = dist x (a • x) := by
    change dist UpperHalfPlane.I ((g⁻¹ * a * (g⁻¹)⁻¹) • UpperHalfPlane.I) = _
    rw [inv_inv, mul_smul, mul_smul, hg]
    have h := (isometry_smul ℍ g).dist_eq UpperHalfPlane.I (g⁻¹ • (a • x))
    rw [hg,smul_inv_smul] at h
    exact h.symm
  have hSet : ((actualFullWindow Δ N).atoms : Set PSL2) = C '' A := by
    ext a
    simp only [Finset.mem_coe,mem_actualFullWindow]
    constructor
    · rintro ⟨ha,hd⟩
      rw [← hC] at ha
      obtain ⟨p,hp,rfl⟩ := Subgroup.mem_map.mp ha
      exact ⟨p,⟨hp,by rwa [← hDisp]⟩,rfl⟩
    · rintro ⟨p,⟨hp,hd⟩,rfl⟩
      refine ⟨?_,by rwa [hDisp]⟩
      rw [← hC]
      exact Subgroup.mem_map.mpr ⟨p,hp,rfl⟩
  change Subgroup.closure ((actualFullWindow Δ N).atoms : Set PSL2) = _
  rw [hSet]
  change Subgroup.closure (C.toMonoidHom '' A) = Δ.val.group
  rw [← MonoidHom.map_closure, show Subgroup.closure A = Γ.val.group from hx, hC]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
