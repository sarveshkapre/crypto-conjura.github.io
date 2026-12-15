/-!
Logical fragment of Definition 8. A type indexes only efficient
implementations. Each predicate means existence of an efficient breaker.
No oracle or computational hardness claims are formalized here.
-/
namespace Minimality

structure Game where
  Impl : Type
  classicalBreak : Impl → Prop
  quantumBreak : Impl → Prop
  simulation : ∀ i, classicalBreak i → quantumBreak i

def Reduction (F Q : Game) : Prop :=
  ∀ f : Q.Impl, ∃ g : F.Impl, F.classicalBreak g → Q.classicalBreak f

def SecureClassically (Q : Game) : Prop :=
  ∃ f : Q.Impl, ¬ Q.classicalBreak f

def SecureQuantumly (Q : Game) : Prop :=
  ∃ f : Q.Impl, ¬ Q.quantumBreak f

def hiddenBit : Game where
  Impl := Unit
  classicalBreak := fun _ => False
  quantumBreak := fun _ => False
  simulation := fun _ h => h

theorem equivalence (F : Game) (admissible : Game → Prop)
    (h : admissible hiddenBit) :
    (∀ Q : Game, admissible Q → Reduction F Q →
        SecureQuantumly Q → SecureQuantumly F) ↔
    (SecureClassically F → SecureQuantumly F) := by
  constructor
  · rintro transfer ⟨g, hg⟩
    apply transfer hiddenBit h
    · intro _
      exact ⟨g, fun b => (hg b).elim⟩
    · exact ⟨(), fun b => b⟩
  · rintro upgrade Q _ red ⟨f, hf⟩
    obtain ⟨g, hg⟩ := red f
    exact upgrade ⟨g, fun b => hf (Q.simulation f (hg b))⟩

#print axioms equivalence
end Minimality
