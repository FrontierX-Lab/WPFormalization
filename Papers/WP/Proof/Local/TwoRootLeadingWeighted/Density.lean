import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Amplitude
import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Caps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Spectral
open WP.Task2.CoefficientsWindows
open WP.V5.CoefficientsVolume.PlanarCap
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
variable {k1 k2 : ℕ}

theorem distinct_root_slots (i : Fin k1) (j : Fin k2) :
    Fin.castAdd k2 i≠Fin.natAdd k1 j := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at he
  have hi:=i.isLt
  omega

/-- The cap product splits into exactly the two independent non-parent slot products. -/
theorem nonparent_product_split (i : Fin k1) (j : Fin k2) (K : Fin (k1+k2)→ℝ) :
    (∏s∈Finset.univ\{Fin.castAdd k2 i,Fin.natAdd k1 j},K s) =
      (∏s∈Finset.univ.erase i,K (Fin.castAdd k2 s))*
      (∏s∈Finset.univ.erase j,K (Fin.natAdd k1 s)) := by
  have h0 (s : Fin k1) :
      Fin.castAdd k2 s∈Finset.univ\{Fin.castAdd k2 i,Fin.natAdd k1 j} ↔
      s∈Finset.univ.erase i := by
    simp [Finset.mem_sdiff,distinct_root_slots]
  have h1 (s : Fin k2) :
      Fin.natAdd k1 s∈Finset.univ\{Fin.castAdd k2 i,Fin.natAdd k1 j} ↔
      s∈Finset.univ.erase j := by
    simp [Finset.mem_sdiff,Ne.symm (distinct_root_slots i s)]
  rw [←Finset.prod_ite_mem_eq,Fin.prod_univ_add]
  simp_rw [h0,h1]
  rw [Finset.prod_ite_mem_eq,Finset.prod_ite_mem_eq]

/-- The one-slot n-scale coefficient, including its own a! and k! exactly once. -/
def attachmentCoefficient (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (lam : ℝ) (a : ℕ) (L : PositiveLengths k) (i : Fin k) : ℝ :=
  (WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/
      ((a.factorial:ℝ)*(k.factorial:ℝ))*
    WP.boundaryFactor (WP.densityY lam) (L.val i)*
    ∏s∈Finset.univ.erase i,(planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re

def attachmentDensity (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (lam : ℝ) (a : ℕ) (L : PositiveLengths k) (i : Fin k) (I : ℝ) : ℝ :=
  (I/(2*Real.pi^2)^WP.dimension 0 (a+k))*attachmentCoefficient P G lam a L i

theorem attachmentCoefficient_nonneg {k : ℕ} (lam : ℝ) (hlam : 0<lam)
    (a : ℕ) (L : PositiveLengths k) (i : Fin k) :
    0≤attachmentCoefficient P G lam a L i := by
  have hx : WP.XR (WP.densityY lam)∈Ico (0 : ℝ) WP.xCritical := by
    have h := (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rw [show 2*(lam/2)=lam by ring] at h
    exact ⟨h.1.le,h.2⟩
  have hcap (s : Fin k) : 0≤(planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re := by
    rw [←(cap_real_hasSum P G (L.val s) _ (L.property s).le hx).tsum_eq]
    exact tsum_nonneg (fun n=>mul_nonneg (cap_coefficient_nonneg P G (L.val s) n) (pow_nonneg hx.1 _))
  have hb : 0≤WP.boundaryFactor (WP.densityY lam) (L.val i) :=
    zero_le_one.trans (WP.one_le_boundaryFactor _ _)
  have hC : 0≤(WP.XR (WP.densityY lam))^((a:ℤ)-1)*
      (2*Real.pi^2)^(-(k:ℤ))/((a.factorial:ℝ)*(k.factorial:ℝ)) :=
    div_nonneg (mul_nonneg (zpow_nonneg hx.1 _)
      (zpow_nonneg (by positivity) _)) (by positivity)
  unfold attachmentCoefficient
  exact mul_nonneg (mul_nonneg hC hb) (Finset.prod_nonneg (fun s _=>hcap s))

end WP.V5.Stage1.TwoRootWeighted
