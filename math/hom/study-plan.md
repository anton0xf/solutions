# План изучения гомотопической теории типов (HoTT) и расслоений с практикой в пруф-ассистентах

на основе обсуждения https://share.google/aimode/CnCiiFn24ABZLmFHn

## 1. Вводные: исходный бэкграунд и цели изучения

### Исходные знания (отправная точка)
* **Математическая база:** стандартная университетская подготовка (математический анализ, линейная алгебра и др.) и начальное, интуитивное представление о топологии.
* **Теория типов и пруф-ассистенты:** пройдена первая книга *Software Foundations* (*Logical Foundations*), есть базовый опыт работы в **Rocq (Coq)** и общее понимание устройства зависимой теории типов Мартина-Лёфа (MLTT).
* **Теория категорий:** знание определений 1-категорий, изоморфизмов, мономорфизмов и функторов, разбор базовых примеров и опыт их формализации в Rocq (см. `solutions/coq/cat`).

### Основные вопросы и цели обучения
1. **Топологическая интуиция:** понять смысл базовых понятий топологии — база, слой, тотальное пространство, расслоение (*fibration*), накрытие, путь, стягиваемость — без погружения в громоздкие доказательства классической алгебраической топологии.
2. **Связь топологии с теорией типов (HoTT):** разобраться, как топологические конструкции переводятся на язык зависимых типов (базовый тип $\leftrightarrow$ база, семейство зависимых типов $\leftrightarrow$ расслоение, $\Sigma$-тип $\leftrightarrow$ тотальное пространство, $\Pi$-тип $\leftrightarrow$ сечение, равенство $\leftrightarrow$ путь, `transport` $\leftrightarrow$ поднятие путей), как устроены унивалентность (`ua`), эквивалентности через стягиваемость слоёв (`isContr (fiber f y)`) и высшие индуктивные типы ($S^1$, двулистные накрытия и др.).
3. **Интерактивная практика в пруф-ассистенте:** закрепить теорию на реальных задачах и доказательствах в пруф-ассистенте (Cubical Agda или Rocq с библиотекой `Coq-HoTT`), используя материалы, изначально построенные вокруг практики в коде, и дополняя их видео для визуальной интуиции.
4. **Категориальная перспектива (на перспективу):** увидеть, как расслоения и зависимые типы связываются с теорией категорий (расслоения Гротендика, категории с семействами — CwF) и $\infty$-группоидами.

---

## 2. Пошаговый маршрут изучения

| Этап | Материалы | Главная задача |
| :--- | :--- | :--- |
| **1. Визуальная интуиция** | [Unwinding Spaces](https://theaxiomacademy.org/learn/algtop-intro-unwinding-spaces) и [лекция Тараса Панова](https://teach-in.ru/lecture/2022-04-11-Panov) | Проследить за поднятием петли и сравнить накрытия с двумя и бесконечным числом листов. |
| **2. Основы HoTT** (1 неделя) | Лекции Дэна Ликаты + *The HoTT Book* (гл. 1, 2, 4) | Понять, как типы становятся пространствами, равенство — путями, а зависимые типы — расслоениями. |
| **3. Практика в коде** | [The HoTT Game](https://thehottgameguide.readthedocs.io/en/latest/) на Cubical Agda параллельно с [курсом Rzk](../../rzk/study/plan.md) | Построить двулистное накрытие и перейти от чётности числа оборотов к целому числу. |
| **4. Категориальная семантика** (опционально) | Барт Якобс, Эмили Риль | Связать зависимые типы с расслоениями Гротендика и $\infty$-группоидами. |

---

## 3. Этап 1: Топологическая интуиция расслоений и гомотопий

1. [Unwinding Spaces](https://theaxiomacademy.org/learn/algtop-intro-unwinding-spaces). Проведи мышкой один оборот по окружности, затем ещё один и один в обратную сторону. Сравни начальную и конечную высоту на винтовой линии. Что можно узнать о пути, если различать только чётные и нечётные этажи?
2. [Тарас Панов, «Геометрия и топология», лекция 16](https://teach-in.ru/lecture/2022-04-11-Panov). Начни с определения накрытия (52:48) и примеров (57:54). К свойству поднятия путей (1:16:40) вернись после первого знакомства с `transport`. Почему для однозначного поднятия нужно выбрать начальную точку?
3. [The HoTT Game, Working with the Circle](https://thehottgameguide.readthedocs.io/en/latest/1-fundamental-group/quest-0.html), часть 1. На рисунке с двумя листами проследи, куда попадает `true` после одного оборота. Сравни с [упражнением 1.2 в Rzk](../../rzk/study/01-paths/02-loops.rzk.md). В обоих случаях достаточно различить один оборот и неподвижную петлю.

**Дополнительно**

* [3Blue1Brown — Topology](https://www.3blue1brown.com/?topic=topology)
  * Начни с [Winding numbers and domain coloring](https://www.3blue1brown.com/?lesson=winding-numbers&topic=topology). Проследи, как по смене цветов вдоль замкнутой кривой можно определить число оборотов её образа вокруг нуля. Сравни с подсчётом оборотов по высоте на винтовой линии.
* **Блог с визуальными разборами: [Math3ma (Tai-Danae Bradley)](https://math3ma.com)**
  * *Что читать:* Заметка [What is a Fibration? (Math3ma)](https://math3ma.com) и раздел [Category Theory on Math3ma](https://math3ma.com). Короткое и ясное объяснение с иллюстрациями, чем расслоение (*fibration*) отличается от прямого произведения и в чём суть свойства поднятия путей (*path lifting*).

---

## 4. Этап 2: Теория — от MLTT к унивалентности и расслоениям

* **Лекции и материалы Дэна Ликаты:**
  * [Страница публикаций и докладов Дэна Ликаты](https://dlicata.wescreates.wesleyan.edu/pubs.html) и [архив постов на блоге HoTT](https://homotopytypetheory.org).
  * *Что смотреть/читать:* Слайды [A Functional Programmer's Guide to Homotopy Type Theory (Dan Licata, ICFP)](https://dlicata.wescreates.wesleyan.edu/pubs/l16icfp/l16icfpslides.pdf), а также видеозаписи его лекций по HoTT с летней школы **OPLSS** (искать на YouTube по запросу `Dan Licata Homotopy Type Theory OPLSS`). Идеально ложатся на знание *Software Foundations*: разбирается равенство как пути, `transport` как поднятие путей в расслоении, унивалентность и окружность $S^1$.
* **Основной учебник: [Homotopy Type Theory: Univalent Foundations of Mathematics (The HoTT Book)](https://homotopytypetheory.org/book/)**
  * В The HoTT Book обращайся к главам по мере решения задач:
    * **Глава 1 (*Type Theory*):** обзор синтаксиса MLTT в нотации HoTT.
    * **Глава 2 (*Homotopy Type Theory*):** ключевая глава — формализация путей, `transport`, `ap` (`cong`), путей в $\Sigma$-типах и интерпретация зависимых типов как расслоений.
    * **Глава 4 (*Equivalences*):** почему наивные обратные функции ломаются на высших путях и зачем эквивалентность определяется через стягиваемость слоёв (`isContr (fiber f y)`).
* **Альтернативный учебник с задачами: [Egbert Rijke — Introduction to Homotopy Type Theory (arXiv:2212.11082)](https://arxiv.org/abs/2212.11082)**
  * Более современное и педагогичное изложение материала с большим количеством упражнений после каждого раздела.

---

## 5. Этап 3: Интерактивная практика в пруф-ассистентах

### Вариант 1. Cubical Agda
Начни с [The HoTT Game](https://thehottgameguide.readthedocs.io/en/latest/). Игру можно проходить параллельно с первыми двумя главами [плана Rzk](../../rzk/study/plan.md).

| Когда | Задания в The HoTT Game | Что сравнить |
| --- | --- | --- |
| Rzk 1.1 | В разделе Trinitarianism пройди [Quest 4](https://thehottgameguide.readthedocs.io/en/latest/0-trinitarianism/quest-4.html) и [Quest 5](https://thehottgameguide.readthedocs.io/en/latest/0-trinitarianism/quest-5.html). К заданиям 0–3 обращайся по мере необходимости. | Как записываются обычные и зависимые пути? |
| Rzk 1.2 | В разделе Fundamental Group of the Circle начни с [Quest 0](https://thehottgameguide.readthedocs.io/en/latest/1-fundamental-group/quest-0.html), особенно части 2. | Как из перестановки получить путь между типами? В Rzk унивалентность передаётся параметром. В Cubical Agda проследи, как действует `flipPath`. |
| После второй главы Rzk | Продолжи [Quest 1](https://thehottgameguide.readthedocs.io/en/latest/1-fundamental-group/quest-1.html), затем пройди задания 2 и [3](https://thehottgameguide.readthedocs.io/en/latest/1-fundamental-group/quest-3.html) того же раздела. | Замени два листа целыми числами. Как восстановить петлю по числу оборотов и доказать, что обе конструкции взаимно обратны? |

**Для углубления после игры**

* [HoTTEST Summer School 2022](https://martinescardo.github.io/HoTTEST-Summer-School/). В лекциях 4–6 Дэн Ликата разбирает высшие индуктивные типы, зависимую элиминацию и фундаментальную группу окружности. Попробуй решить задания школы без подсказок игры.
* Anders Mörtberg — [введение в Cubical Agda на HoTTEST 2022](https://www.youtube.com/watch?v=x4cz1OgpU3M) и [конспект лекции 7](https://martinescardo.github.io/HoTTEST-Summer-School/Lecture7-notes.html). Посмотри, как пути задаются функциями из интервала и как из этого получается функциональная экстенсиональность.
* К упражнению Rzk 1.2 — [доклад Мёртберга на Every Proof Assistant](https://vimeo.com/459020971) и [код доклада](https://agda.github.io/cubical/Cubical.Talks.EPA2020.html). Найди `notPath` в разделе Booleans. Почему в Cubical Agda для `transport notPath true ≡ false` хватает `refl`, а в Rzk для `moves` понадобилось доказательство?
* [CQTS, Introduction to Homotopy Type Theory in Cubical Agda](https://cqts.github.io/introduction-to-cubical/index.html). Во второй части учебника обратись к §2.6 об унивалентности, если интересно, как вычисляется перенос. В §2.8 разбираются множества и высшие типы.
* [Стандартная библиотека Cubical Agda](https://github.com/agda/cubical). Сравни собственные определения с библиотечными.

### Вариант 2. Rocq / Coq (остаться в привычном окружении и тактиках)
В классическом Rocq унивалентность и высшие индуктивные типы подключаются аксиоматически (транспорт вдоль `ua` не вычисляется сам по `refl`, а переписывается через леммы), зато не нужно изучать новый синтаксис.

* **Основная библиотека: [HoTT/Coq-HoTT на GitHub](https://github.com)**
  * Содержит формализацию большинства теорем из *The HoTT Book*, а также заготовки упражнений из книги.
* **Репозиторий с разобранными упражнениями: [ezyang/HoTT-coqex на GitHub](https://github.com)**
  * Удобно использовать для самопроверки при решении задач по главам *The HoTT Book*.
* **Учебные материалы:** Туториал Андреа Бауэра [andrejbauer/HoTT-tutorial на GitHub](https://github.com) (искать также лекции по запросу `Andrej Bauer Homotopy Type Theory Coq`).

---

## 6. Этап 4: Связь с теорией категорий и высшими категориями

* **Книга: [Bart Jacobs — Categorical Logic and Type Theory (Elsevier)](https://elsevier.com)**
  * Фундаментальный труд о том, как зависимые типы моделируются **расслоениями Гротендика** (*Grothendieck fibrations* / *Comprehension categories*).
* **Обзорные материалы по CwF (*Categories with Families*):**
  * Статьи Питера Дибьера (*Peter Dybjer — Internal Type Theory*) и Мартина Хофманна (*Martin Hofmann — Syntax and Semantics of Dependent Types*) о категориальной семантике контекстов, подстановок и зависимых типов.
* **Заметки по синтетической теории высших категорий: [Emily Riehl — Synthetic Higher Category Theory (PDF)](https://github.io)**
  * Взгляд сверху на то, как гомотопическая теория типов выступает внутренним языком $\infty$-группоидов и высших категорий.
