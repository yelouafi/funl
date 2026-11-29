import { Popover } from "@base-ui/react/popover";
import { useEffect, useState } from "react";
import { intro } from "./intro.tsx";
import type { Part } from "./parts.tsx";
import { ShowsInconclusiveContext } from "./Runnable.tsx";
import { runner } from "./runner.tsx";
import { tour } from "./tour.tsx";
import { verifier } from "./verifier.tsx";
import styles from "./Guide.module.css";

const parts: readonly Part[] = [intro, tour, runner, verifier];

/** A place in the guide, written in the address as `#/part/section`. */
interface Place {
  readonly part: Part;
  readonly section: string | null;
}

function placeOf(hash: string): Place {
  const [, partId, sectionId] = hash.split("/");
  const part = parts.find((item) => item.id === partId) ?? intro;
  const section = part.sections.find((item) => item.id === sectionId);
  return { part, section: section?.id ?? null };
}

/** Sections whose heading has passed this far down the window count as being read. */
const READING_LINE = 140;

/** The section in view, for the rail: the last one whose heading is above the reading line. */
function useReading(part: Part): string | null {
  const [reading, setReading] = useState<string | null>(null);
  useEffect(() => {
    let frame = 0;
    const update = () => {
      frame = 0;
      let current: string | null = null;
      for (const section of part.sections) {
        const element = document.getElementById(section.id);
        if (element && element.getBoundingClientRect().top <= READING_LINE) current = section.id;
      }
      setReading(current);
    };
    const onScroll = () => {
      if (frame === 0) frame = window.requestAnimationFrame(update);
    };
    update();
    window.addEventListener("scroll", onScroll, { passive: true });
    return () => {
      window.removeEventListener("scroll", onScroll);
      if (frame !== 0) window.cancelAnimationFrame(frame);
    };
  }, [part]);
  return reading;
}

/** This part's sections, the one being read marked: the rail, and its menu on a narrow screen. */
function SectionList({
  part,
  reading,
  onPick,
}: {
  readonly part: Part;
  readonly reading: string | null;
  readonly onPick?: () => void;
}) {
  return (
    <ol>
      {part.sections.map((section, index) => (
        <li key={section.id}>
          <a
            href={`#/${part.id}/${section.id}`}
            aria-current={section.id === reading ? "location" : undefined}
            onClick={onPick}
          >
            <span>{index + 1}</span>
            {section.title}
          </a>
        </li>
      ))}
    </ol>
  );
}

/** On a narrow screen the rail is hidden: this button opens it as a menu, with the parts above it. */
function SectionsMenu({ part, reading }: { readonly part: Part; readonly reading: string | null }) {
  const [open, setOpen] = useState(false);
  return (
    <Popover.Root open={open} onOpenChange={setOpen}>
      <Popover.Trigger className={styles.railToggle} aria-label={`Sections of ${part.title}`}>
        ☰
      </Popover.Trigger>
      <Popover.Portal>
        <Popover.Positioner
          side="bottom"
          align="start"
          sideOffset={4}
          className={styles.railPositioner}
        >
          <Popover.Popup className={styles.railMenu}>
            <nav aria-label="Parts" className={styles.railMenuParts}>
              {parts.map((item) => (
                <a
                  key={item.id}
                  href={`#/${item.id}`}
                  aria-current={item === part ? "page" : undefined}
                  onClick={() => setOpen(false)}
                >
                  <span>{item.kicker}</span>
                  {item.title}
                </a>
              ))}
            </nav>
            <nav aria-label={`Sections of ${part.title}`}>
              <SectionList part={part} reading={reading} onPick={() => setOpen(false)} />
            </nav>
          </Popover.Popup>
        </Popover.Positioner>
      </Popover.Portal>
    </Popover.Root>
  );
}

export function Guide() {
  const [place, setPlace] = useState<Place>(() => placeOf(window.location.hash));
  useEffect(() => {
    const onHashChange = () => setPlace(placeOf(window.location.hash));
    window.addEventListener("hashchange", onHashChange);
    return () => window.removeEventListener("hashchange", onHashChange);
  }, []);
  // A new address shows its section, or the top of its part.
  useEffect(() => {
    if (place.section === null) window.scrollTo(0, 0);
    else document.getElementById(place.section)?.scrollIntoView();
  }, [place]);
  const { part } = place;
  const reading = useReading(part);
  const next = parts[parts.indexOf(part) + 1];

  return (
    <div className={styles.guide}>
      <a className={styles.skip} href="#text">
        Skip to the text
      </a>
      <header className={styles.top}>
        <SectionsMenu part={part} reading={reading} />
        <a className={styles.brand} href="#/intro">
          funl <span>/ guide</span>
        </a>
        <nav className={styles.partNav} aria-label="Parts">
          {parts.map((item) => (
            <a
              key={item.id}
              href={`#/${item.id}`}
              aria-current={item === part ? "page" : undefined}
            >
              <span>{item.kicker}</span> {item.title}
            </a>
          ))}
        </nav>
        <a className={styles.out} href="./debugger.html">
          debugger ↗
        </a>
      </header>
      <div className={styles.frame}>
        <nav className={styles.rail} aria-label={`Sections of ${part.title}`}>
          <SectionList part={part} reading={reading} />
        </nav>
        <article className={styles.article} id="text" key={part.id}>
          <header className={styles.partHead}>
            <p className={styles.kicker}>{part.kicker}</p>
            <h1>{part.title}</h1>
            {part.lede !== undefined && <p className={styles.lede}>{part.lede}</p>}
          </header>
          <ShowsInconclusiveContext value={part.showsInconclusive === true}>
            {part.sections.map((section, index) => (
              <section key={section.id} id={section.id} className={styles.section}>
                <h2>
                  <a href={`#/${part.id}/${section.id}`} className={styles.num}>
                    {index + 1}
                  </a>
                  {section.title}
                </h2>
                {section.body}
              </section>
            ))}
          </ShowsInconclusiveContext>
          <footer className={styles.next}>
            {next ? (
              <a href={`#/${next.id}`}>
                <span>{next.kicker}</span>
                {next.title} →
              </a>
            ) : (
              <a href="./debugger.html">
                <span>Then</span>
                Step through any of it in the debugger →
              </a>
            )}
          </footer>
        </article>
      </div>
    </div>
  );
}
