import Papers.WP.Proof.Local.WordGraphBorel.TranslatedAxis
import Papers.WP.Proof.Local.WordMinimum.Graph
import Papers.WP.Proof.Local.TupleAnnular.ShortWordBounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.WordGraphBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.WordMinimum WP.V5.Local.AxisIntersection

abbrev LetterIndex (j : ℕ) := Fin j × Bool
abbrev ShortWordIndex (j : ℕ) := Sum (LetterIndex j) (LetterIndex j × LetterIndex j)

def letterAt {j : ℕ} (a : Fin j → PSL2) (i : LetterIndex j) : PSL2 :=
  if i.2 then (a i.1)⁻¹ else a i.1

def shortWordAt {j : ℕ} (a : Fin j → PSL2) : ShortWordIndex j → PSL2
  | .inl i => letterAt a i
  | .inr (i,k) => letterAt a i * letterAt a k

theorem mem_basedLetters_iff {j : ℕ} (a : Fin j → PSL2) (w : PSL2) :
    w ∈ basedLetters a ↔ ∃ i : LetterIndex j, letterAt a i=w := by
  constructor
  · intro hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨(i,false),rfl⟩
    · obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨(i,true),rfl⟩
  · rintro ⟨⟨i,b⟩,rfl⟩
    cases b <;> simp [letterAt,basedLetters]

theorem mem_shortBasedWords_iff {j : ℕ} (a : Fin j → PSL2) (w : PSL2) :
    w ∈ shortBasedWords a ↔ ∃ i : ShortWordIndex j, shortWordAt a i=w := by
  constructor
  · intro hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨i,hi⟩ := (mem_basedLetters_iff a w).mp hw
      exact ⟨.inl i,hi⟩
    · obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp hw
      obtain ⟨i,rfl⟩ := (mem_basedLetters_iff a b).mp hb
      obtain ⟨k,rfl⟩ := (mem_basedLetters_iff a c).mp hc
      exact ⟨.inr (i,k),rfl⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i =>
      exact Finset.mem_union_left _ ((mem_basedLetters_iff a _).mpr ⟨i,rfl⟩)
    | inr ik =>
      exact Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨letterAt a ik.1,
        (mem_basedLetters_iff a _).mpr ⟨ik.1,rfl⟩,letterAt a ik.2,
        (mem_basedLetters_iff a _).mpr ⟨ik.2,rfl⟩,rfl⟩)

theorem continuous_letterAt {j : ℕ} (i : LetterIndex j) :
    Continuous (fun a : Fin j → PSL2 => letterAt a i) := by
  obtain ⟨i,b⟩ := i
  cases b
  · exact continuous_apply i
  · exact (continuous_apply i).inv

theorem continuous_shortWordAt {j : ℕ} (i : ShortWordIndex j) :
    Continuous (fun a : Fin j → PSL2 => shortWordAt a i) := by
  cases i with
  | inl i => exact continuous_letterAt i
  | inr ik => exact (continuous_letterAt ik.1).mul (continuous_letterAt ik.2)

/-- Exact original B union B² graph, using a fixed finite word index only to
express membership. Repeated words are NOT counted as distinct atoms. -/
theorem mem_shortBasedWordGraph_iff {j : ℕ} (Gamma : SurfaceGroup)
    (a : Fin j → PSL2) (z : ℍ) :
    z ∈ wordGraph Gamma (shortBasedWords a) ↔
      ∃ i : ShortWordIndex j, IsAxial (shortWordAt a i) ∧
        z ∈ translatedAxis Gamma (shortWordAt a i) := by
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    have hwm := (Finset.mem_filter.mp w.property).1
    have hax := (Finset.mem_filter.mp w.property).2
    obtain ⟨i,hi⟩ := (mem_shortBasedWords_iff a w.val).mp hwm
    exact ⟨i,hi.symm ▸ hax,hi.symm ▸ hw⟩
  · rintro ⟨i,hax,hz⟩
    let w : axialWords (shortBasedWords a) :=
      ⟨shortWordAt a i,Finset.mem_filter.mpr ⟨(mem_shortBasedWords_iff a _).mpr ⟨i,rfl⟩,hax⟩⟩
    exact mem_iUnion.mpr ⟨w,hz⟩

end WP.V5.Local.WordGraphBorel
