import ProgramLogics.SeparationLogic.Heap


-- definition of assertions

def Assertion : Type := Heap → Prop

-- connectives of assertions

def aimp (P Q : Assertion) : Prop :=
  ∀ h, P h → Q h

infix:95 "-->>" => aimp

def aexists {A : Type}(P : A → Assertion) : Assertion :=
  fun h => ∃ a : A, P a h

def aforall {A : Type}(P : A → Assertion) : Assertion :=
  fun h => ∀ a : A, P a h

-- definition of empty heap

def emp : Assertion := fun h => h = hempty

-- pure predicate

def hpure (P : Prop) : Assertion :=
  fun h => P ∧ h = hempty

-- assertion that v is at address l

def contains (l: Addr) (v : ℕ) : Assertion :=
  fun h => h = hupdate l v hempty

def valid (l : Addr) : Assertion :=
  aexists (contains l)

-- seperating conjunction

def sepconj (P Q : Assertion) : Assertion :=
  fun h => ∃ h1 h2, P h1 ∧
                    Q h2 ∧
                    hdisjoint h1 h2 ∧ h = hunion h1 h2

infixl:65 "**" => sepconj

-- pure conjunction

def pureconj (P : Prop)(Q : Assertion) : Assertion :=
  fun h => P ∧ Q h

infixl:60 "/\\" => pureconj
