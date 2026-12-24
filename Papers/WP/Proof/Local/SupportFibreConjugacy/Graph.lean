import Papers.WP.Proof.Local.SupportFibreConjugacy.Configuration
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FrameConjugacy WP.V5.Local.JointSupport WP.V5.Local.WordLines
open WP.V5.Local.WordMinimum WP.V5.Local.WordGraphBorel WP.V5.Local.BasedCarrier
open WP.V5.Spectral.QuotientConjugacyProof

/-- Formal B∪B² words commute exactly with actual PSL conjugation. -/
theorem shortWordAt_conjugacy {j : ℕ} (C : PSL2) (a : Fin j → PSL2) (i : ShortWordIndex j) :
    shortWordAt (fun k => C*a k*C⁻¹) i=C*shortWordAt a i*C⁻¹ := by
  cases i with
  | inl i =>
    obtain ⟨i,b⟩ := i
    cases b
    · rfl
    · dsimp [shortWordAt,letterAt]
      group
  | inr ik =>
    obtain ⟨⟨i,b⟩,⟨k,c⟩⟩ := ik
    cases b <;> cases c <;> (dsimp [shortWordAt,letterAt]; group)

variable (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group)
include hC

/-- Full translated axis unions, not merely individual conjugate classes. -/
theorem translatedAxis_conjugacy (w : PSL2) :
    translatedAxis Delta (C*w*C⁻¹)=(fun z : ℍ => C • z) '' translatedAxis Gamma w := by
  ext z
  constructor
  · intro hz
    obtain ⟨b,x,hx,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := (conjugate_axisSet C w) ▸ hx
    let a := (deckEquiv Gamma Delta C hC).symm b
    have he : (b : PSL2)=C*(a : PSL2)*C⁻¹ := by
      exact (congrArg Subtype.val ((deckEquiv Gamma Delta C hC).apply_symm_apply b)).symm
    refine ⟨(a : PSL2) • y,mem_iUnion.mpr ⟨a,y,hy,rfl⟩,?_⟩
    rw [he]
    simp only [mul_smul,inv_smul_smul]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hy
    let b := deckEquiv Gamma Delta C hC a
    refine mem_iUnion.mpr ⟨b,C • x,?_,?_⟩
    · rw [conjugate_axisSet]
      exact ⟨x,hx,rfl⟩
    · change (C*(a : PSL2)*C⁻¹) • (C • x)=C • ((a : PSL2) • x)
      simp only [mul_smul,inv_smul_smul]

/-- The ENTIRE actual B∪B² graph is carried by the same plane isometry. -/
theorem shortWordGraph_conjugacy {j : ℕ} (a : Fin j → PSL2) :
    wordGraph Delta (TupleAnnular.shortBasedWords (fun i => C*a i*C⁻¹))=
      (fun z : ℍ => C • z) '' wordGraph Gamma (TupleAnnular.shortBasedWords a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,hz⟩ := (mem_shortBasedWordGraph_iff Delta _ z).mp hz
    rw [shortWordAt_conjugacy] at hi hz
    have hi' := (SupportConjugation.isAxial_conjugate_iff C _).mp hi
    rw [translatedAxis_conjugacy Gamma Delta C hC] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,(mem_shortBasedWordGraph_iff Gamma a y).mpr ⟨i,hi',hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,hy⟩ := (mem_shortBasedWordGraph_iff Gamma a y).mp hy
    apply (mem_shortBasedWordGraph_iff Delta _ _).mpr
    refine ⟨i,?_,?_⟩
    · rw [shortWordAt_conjugacy]
      exact SupportConjugation.isAxial_conjugate C _ hi
    · rw [shortWordAt_conjugacy,translatedAxis_conjugacy Gamma Delta C hC]
      exact ⟨y,hy,rfl⟩

end WP.V5.Local.SupportFibreConjugacy
